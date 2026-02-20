{-# LANGUAGE OverloadedStrings #-}

module Huron.Pretty where

import           Huron.Compile.Symbols
import           Huron.Compile.Types
--import           Huron.Dialects.Arith

import           Control.Monad.State (State, StateT(..), runState, runStateT, state, get, put, lift)
import           Control.Monad.Trans.Maybe (runMaybeT)
import           Control.Monad.Writer (runWriter, tell)

import           Data.Functor.Const (Const(..))
import           Data.Functor.Sum (Sum(..))
import qualified Data.Map.Strict as Map
import           Data.Maybe (fromMaybe)
import           Data.Monoid (Any(..))
import           Data.String (fromString)
import qualified Data.Text as T
import           Data.Typeable

import           Prettyprinter
import           Prettyprinter.Render.Terminal

newtype NameTracker = NameTracker (Map.Map VarName Int)

emptyNameTracker :: NameTracker
emptyNameTracker = NameTracker mempty

bumpName :: VarName -> NameTracker -> (VarName, NameTracker)
bumpName n@(VarName n') (NameTracker names) =
    let i = fromMaybe 0 (Map.lookup n names)
        n'' = n' <> "_" <> fromString (show i)
        names' = Map.insert n (succ i) names
    in (VarName n'', NameTracker names')

type PrintLayout dialects = Layout (Const (PrintOp dialects))

data PrintOp (dialects :: [DialectKind]) where
    PrintOp :: VarName -> OperandInfo dialects a -> PrintOp dialects

formatProgram :: forall p res. (GenericProgram p, KnownDialects (ProgramDialects p))
              => p () res -> Doc AnsiStyle
formatProgram = formatProgramWithNotes (\_ -> Nothing)

formatProgramWithNotes :: forall p res. (GenericProgram p, KnownDialects (ProgramDialects p))
                       => (forall a b. p a b -> Maybe (Doc AnsiStyle)) -> p () res -> Doc AnsiStyle
formatProgramWithNotes mkNote p =
  let (_, _, r) = formatProgram' (knownDialects @(ProgramDialects p)) mkNote emptyNameTracker EmptyL p
  in r

formatProgramToString :: forall p res
                       . (GenericProgram p, KnownDialects (ProgramDialects p))
                      => p () res -> String
formatProgramToString = show . formatProgram

formatProgramToStringWithNotes :: forall p res. (GenericProgram p, KnownDialects (ProgramDialects p))
                               => (forall a b. p a b -> Maybe String) -> p () res -> String
formatProgramToStringWithNotes f = show . formatProgramWithNotes (fmap fromString . f)

formatProgramWithNotesAndNames :: forall p a res. (GenericProgram p, KnownDialects (ProgramDialects p))
                               => (forall a b. p a b -> Maybe (Doc AnsiStyle)) -> Layout (Const (PrintOp (ProgramDialects p))) a -> p a res -> Doc AnsiStyle
formatProgramWithNotesAndNames f i p =
  let (_, _, r) = formatProgram' (knownDialects @(ProgramDialects p)) f emptyNameTracker i p
  in r

formatProgram' :: forall p res args result
                . GenericProgram p
               => DialectSet (ProgramDialects p) -> (forall a b. p a b -> Maybe (Doc AnsiStyle))
               -> NameTracker -> PrintLayout (ProgramDialects p) args -> p args result
               -> (NameTracker, Layout (Sum (Const (PrintOp (ProgramDialects p))) (Const (PrintOp (ProgramDialects p)))) result, Doc AnsiStyle)
formatProgram' ds mkNote names args p@(viewAtom -> AtomG dialect (op :: dialect d (Atom args result))) =
  case getDialectFromSet ds dialect of
    Dict ->
        -- Examine the input structure. AnyL ops are ignored, as these represent values being
        -- threaded through. We consult the transfer function to figure out exactly which arguments
        -- are threaded through.
        case opDescription ds op of

          -- Print according to the input and output layout
          --
          -- Operations are only printed explicitly if they have explicit formal arguments or
          -- produce formal outputs. If they do not then this is considered a 'dataflow' or
          -- 'structural' operations.
          --
          -- Dataflow operations just permute the data stream and don't need explicit
          -- mention. Instead, we just pass printLayout through them and continue.
          --
          -- The last kind of op is a structural op which takes in all wildcard values, but may
          -- permute it via its subprograms. In this case, the subprograms are printed out in order.
          OpDescription (OpName nm) inputLayout mkOutputLayout ->
              let ((mOverride, res), (nms', mRegionDoc)) =
                      flip runState (names, Nothing) $
                        let def = do
                              (_, l) <- mkOutputLayout dialect (inlLayout args)
                                          id (fmap InR . allocateName)
                                          op'
                              pure (Nothing, l)

                            op' = fmapProgram id (\pgm -> GetProgramStructure printSubProgram pgm) op
                            op'' = fmapProgram id (\(GetProgramStructure t i) -> RegionFormatter i (\l -> lift $ StateT $ \(nms, rgns) -> do
                                                                                                            ((_, out), (nms', mDoc)) <- runStateT (t i l) (nms, Nothing)
                                                                                                            let doc = case mDoc of { Nothing -> mempty; Just d -> d }
                                                                                                            pure ((doc, out), (nms', rgns)))) op'
                        in case queryInterface @PrettyOp (Proxy @dialect) of
                             Just Dict -> do
                               mRes <- runMaybeT (prettyOp ds args (lift . allocateName) op'')
                               case mRes of
                                 Just (doc, res) -> pure (Just doc, res)
                                 Nothing -> def
                             Nothing -> def

                  regionDoc = case mRegionDoc of { Nothing -> mempty; Just r -> r }

                  allocateName :: ResultInfo (ProgramDialects p) x -> State (NameTracker, Maybe (Doc AnsiStyle)) (Const (PrintOp (ProgramDialects p)) a)
                  allocateName op@(OperandInfo { opNameTemplate = nm }) = do
                    (nms, doc) <- get
                    let (nm', nms') = bumpName nm nms
                    put (nms', doc)
                    pure (Const (PrintOp nm' op))

                  printSubProgram :: p a b -> Layout (Sum (Const (PrintOp (ProgramDialects p))) (Const (PrintOp (ProgramDialects p)))) a -> State (NameTracker, Maybe (Doc AnsiStyle)) (p a b, Layout (Sum (Const (PrintOp (ProgramDialects p))) (Const (PrintOp (ProgramDialects p)))) b)
                  printSubProgram pgm' args' = do
                    (nms', doc') <- get
                    let (nms'', res, doc'') = formatProgram' ds mkNote nms' (fmapLayout oneSum args') pgm'
                    put (nms'', Just (appendRegion doc' doc''))

                    -- If names are coming from a subprogram, then we move them into the InL constructor, indicating they were not produced by *this* op
                    pure (pgm', inlLayout (fmapLayout oneSum res))

                  appendRegion a b
                      | needsExplicitPrint =
                          case a of
                            Nothing -> braces b
                            Just a' -> braces a' <> line <> braces b
                      | otherwise = case a of { Nothing -> b; Just a' -> a' <> b }

                  collectInputs :: forall args' m. PrintLayout (ProgramDialects p) args' -> InputLayout (OperandInfo (ProgramDialects p)) args' -> [(VarName, Doc AnsiStyle)] -- TODO probably can make this more general
                  collectInputs _ (XL AnyL) = []
                  collectInputs (CombineL a b) (CombineL c d) = collectInputs a c <> collectInputs b d
                  collectInputs EmptyL EmptyL = []
                  collectInputs (ScalarL (Const (PrintOp nm _))) (ScalarL OperandInfo { opType = TypeW (getDialectFromSet ds -> Dict) ty }) = [(nm, formatType ty)]

                  inputs :: [(VarName, Doc AnsiStyle)]
                  inputs = collectInputs args inputLayout
                  (argNames, argTypes) = unzip inputs
                  needsExplicitPrint = getAny (foldLayout (Any . isInR) res) || not (null inputs) || not (null attrss)

                  defaultDoc = (if needsExplicitPrint then formattedOp
                                else mempty) <> regionDoc <>
                               (if needsExplicitPrint then
                                    case mkNote p of { Nothing -> mempty; Just x -> " --" <+> x }
                                else mempty)
                  doc = case mOverride of
                          Nothing -> defaultDoc
                          Just doc -> doc

                  DialectName d = dialectName @dialect
--
--                  (res', nms'') = flip runState nms' $
--                                  flip traverseLayout res $
--                                  \case
--                                   InL varInfo -> pure (InL varInfo)
--                                   InR (Const newVar) -> do
--                                     nm' <- state (bumpName (opNameTemplate newVar))
--                                     pure (InR (Const (PrintOp nm' newVar)))

                  results = foldLayout (\case { InL _ -> []; InR (Const (PrintOp outNm OperandInfo { opType = TypeW (getDialectFromSet ds -> Dict) ty })) -> [(outNm, formatType ty)] }) res
                  (resNms, resTys) = unzip results
                  assign = case resNms of
                             [] -> mempty
                             _ -> mconcat (punctuate (comma <> " ") (map formatVarName resNms)) <+> "= "

                  outputTypesDoc = case resTys of
                                     []  -> mempty
                                     [x] -> "->" <+> x
                                     xs  -> "->" <+> parens (mconcat (punctuate (comma <> " ") xs))
                  argTypesDoc = parens (mconcat (punctuate (comma <> " ") argTypes))
                  argsDoc = parens (mconcat (punctuate (comma <> " ") (map formatVarName argNames)))

                  formattedOp = assign <> pretty d <> "." <> pretty nm <>
                                argsDoc <+> attrs <> ": " <> argTypesDoc <+> outputTypesDoc <> line

                  Const attrss = opAttributes ds (\a -> Const [a]) op
                  attrs = case attrss of
                           [] -> mempty
                           xs -> braces (mconcat (punctuate (comma <> " ") (map formatAttr xs))) <> " "

             in (nms', res, doc)

--        case opKind op of
--          Structural opStructure ->
--            -- A structural op is one which sequences its programs somehow
--            let (((_, _, res), names'), d) =
--                    runWriter (runStateT (opStructure (\pgm input _ ->
--                                                        StateT $ \names ->
--                                                          let (names', res, doc) = formatProgram' names input pgm
--                                                          in tell doc >> pure ((Const (), IgnoreL @InputL, res), names')) args IgnoreL) names)
--            in (names', res, d)
--          DataFlow opTransfer ->
--            (names, opTransfer args, mempty)
--          Primitive _ res ->
--              let OpName nm = opName op
--                  DialectName d = dialectName @dialect
--
--                  argNames = foldLayout (\(Const (PrintOp nm _)) -> [nm]) args>
--                  argTypes = foldLayout (\(Const (PrintOp _ OperandInfo { opType = TypeW (getDialect -> Dict) ty })) ->
--                                             [formatType ty]) args
--
--                  resDoc =
--                      let ress = foldLayout (\(Const (PrintOp _ OperandInfo { opType = TypeW (getDialect -> Dict) ty })) -> [formatType ty]) res'
--                      in case ress of
--                           [x] -> x
--                           _ -> "(" <> mconcat (punctuate (comma <> " ") ress) <> ")"
--
--                  assign =
--                      let assigns = foldLayout (\(Const (PrintOp nm _)) -> [nm]) res'
--                      in case assigns of
--                           [] -> mempty
--                           _  -> mconcat (punctuate (comma <> " ") (map formatVarName assigns)) <+> "= "
--
--                  (res', names') = runState (traverseLayout (\(Const o) ->
--                                                                 do nm' <- state (bumpName (opNameTemplate o))
--                                                                    pure (Const (PrintOp nm' o))) res) names
--
--                  attrs =
--                      let Const attrss = opAttributes (knownDialects @dialects) (\a -> Const [a]) op
--                      in case attrss of
--                           [] -> mempty
--                           xs -> "{" <> mconcat (punctuate (comma <> " ") (map formatAttr xs)) <> "} "
--              in (names', res',
--                  assign <>
--                  pretty d <> "." <> pretty nm <>
--                  "(" <> mconcat (punctuate (comma <> " ") (map formatVarName argNames)) <>
--                  ")" <+> attrs <> ": (" <> mconcat (punctuate (comma <> " ") argTypes) <> ") -> " <> resDoc <> line )

formatType :: forall dialect ty pgm. Dialect dialect => dialect pgm (Type ty) -> Doc AnsiStyle
formatType ty =
  case queryInterface @PrettyType (Proxy @dialect) of
    Nothing ->
      let DialectName d = dialectName @dialect
          TypeName t = typeName ty
      in "!" <> pretty d <> "." <> pretty t
    Just Dict -> prettyType ty

formatProgramType :: DialectSet ds -> Types ds ty -> Doc AnsiStyle
formatProgramType ds (TypeW (getDialectFromSet ds -> Dict) a) = formatType a

formatVarName :: VarName -> Doc AnsiStyle
formatVarName (VarName x) = "%" <> pretty x

formatAttr :: Attr -> Doc AnsiStyle
formatAttr (Attr (AttrName nm) v) =
    pretty nm <+> "=" <+> fromString (attrFormat Formatter { formatterType = \ds (TypeW l t) -> case getDialectFromSet ds l of { Dict -> show (formatType t) } } v) -- TODO

class PrettyType (dialect :: DialectKind) where
    prettyType :: dialect pgm (Type t) -> Doc AnsiStyle
class PrettyOp (dialect :: DialectKind) where
    prettyOp   :: MonadFail m
               => DialectSet (ProgramDialects pgm) -> PrintLayout (ProgramDialects pgm) a
               -> (forall a. ResultInfo (ProgramDialects pgm) a -> m (Const (PrintOp (ProgramDialects pgm)) a))
               -> dialect (RegionFormatter pgm m (Sum (Const (PrintOp (ProgramDialects pgm))) (Const (PrintOp (ProgramDialects pgm))))) (Atom a b)
               -> m (Doc AnsiStyle, Layout (Sum (Const (PrintOp (ProgramDialects pgm))) (Const (PrintOp (ProgramDialects pgm)))) b)

data RegionFormatter pgm m f a b where
    RegionFormatter :: pgm a b
                    -> (Layout f a -> m (Doc AnsiStyle, Layout f b))
                    -> RegionFormatter pgm m f a b

type instance ProgramDialects (RegionFormatter pgm m f) = ProgramDialects pgm

symbolNameF :: SymbolName -> Doc AnsiStyle
symbolNameF (SymbolName s) = "@" <> fromString (T.unpack s)
