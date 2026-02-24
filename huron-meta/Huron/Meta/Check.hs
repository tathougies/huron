module Huron.Meta.Check where

import Huron.Meta.Grammar

import Control.Monad.State
import Control.Monad (when, unless)

import Data.Foldable (find)
import Data.Traversable (traverse)

newtype Errors a = Errors (Either [Error] a) deriving newtype Functor

runErrors :: Errors a -> Maybe a
runErrors (Errors Left {}) = Nothing
runErrors (Errors (Right x)) = Just x

instance Applicative Errors where
    Errors (Left a) <*> Errors (Left b) = Errors (Left (a <> b))
    Errors (Left a) <*> _ = Errors (Left a)
    _ <*> Errors (Left b) = Errors (Left b)
    Errors (Right f) <*> Errors (Right x) = Errors (Right (f x))

    pure x = Errors (Right x)

instance Monad Errors where
    Errors (Left a) >>= _ = Errors (Left a)
    Errors (Right x) >>= f = f x

data Where = InTheContextOf DeclName Where | InTheDecl DeclName Where
           | InTheArrow Set Where | Here deriving Show

data DeclName = TheValueTypeDecl Identifier
              | TheNativeTypeDecl Identifier
              | TheOpDecl Identifier
                deriving Show

data Error = Error Where ErrorKind deriving Show

data ErrorKind = TypeRedeclared Identifier | IllFormedPair Set HigherKind HigherKind | IllFormedArrow HigherKind HigherKind
               | NestedArrow | NameAlreadyDefined Identifier | NoSuchType Identifier | IllFormedNamedArgument HigherKind
               | IllFormedScalarArgument HigherKind deriving Show

data ResolvedDialect
    = ResolvedDialect
    { rdBase :: DialectSpec
    , rdValueTypes :: [ ResolvedValueType ]
    , rdOps :: [ ResolvedOpDesc ]
    }

data ResolvedValueType
    = ResolvedValueType
    { rvtBase     :: ValueType
    , rvtStratifiedContext :: StratifiedContext
    }

data OpInputLayout
    = OpFreeL
    | OpCombineL OpInputLayout OpInputLayout
    | OpEmptyL
    | OpScalarL Identifier Set
      deriving Show

data ResolvedOpDesc
    = ResolvedOpDesc
    { rodBase :: OpDesc
    , rodStratifiedContext :: StratifiedContext

    -- these are type vars for which we muts keep the types
    , rodNamedLayout :: OpInputLayout
    , rodNeededLayouts :: [Identifier]
    }

data StratifiedContext
    = StratifiedContext
    { scDialect :: DialectSpec
    , scTypedVars :: [(ForAll, HigherKind)]
    } deriving Show

scCartesianVars, scTypeVars, scValueVars :: StratifiedContext -> [ForAll]
scCartesianVars = scVarsOfKind HKCartesian
scTypeVars = scVarsOfKind HKType
scValueVars = scVarsOfKind HKValue

scVarsOfKind :: HigherKind -> StratifiedContext -> [ForAll]
scVarsOfKind k sc = map fst $
                    filter (\(f, k') -> k == k') (scTypedVars sc)

data HigherKind
    = HKType -- ^ The kind of value types
    | HKCartesian -- ^ The kind of cartesian forms ((a, b), ...)
    | HKValue -- ^ The kind of values
      deriving (Show, Eq)

reportAt :: Where -> ErrorKind -> Errors a
reportAt wh k = Errors (Left [Error wh k])

report :: ErrorKind -> Errors a
report = reportAt Here

within :: (Where -> Where) -> Errors a -> Errors a
within what (Errors e) =
    Errors $
    case e of
      Left es -> Left (map (\(Error wh x) -> Error (what wh) x) es)
      Right a -> Right a

checkDialect :: DialectSpec -> Either [Error] ResolvedDialect
checkDialect ds =
    let Errors e = checkDialectM ds
    in e

checkDialectM :: DialectSpec -> Errors ResolvedDialect
checkDialectM ds =
    (\valueTypes ops ->
         ResolvedDialect { rdBase = ds
                         , rdValueTypes = valueTypes
                         , rdOps = ops })
     <$> traverse (checkValueType ds) (dsValueTypes ds)
     <*> traverse (checkOpDesc ds) (dsOps ds)

noArrows :: Set -> Errors ()
noArrows SetArrow {} = report NestedArrow
noArrows (SetPair a b) = noArrows a *> noArrows b
noArrows _ = pure ()

noOpArrows :: OpType -> Errors ()
noOpArrows (OpTypeSet s) = noArrows s
noOpArrows (OpTypeNamed _ s) = noArrows s
noOpArrows (OpTypePair a b) = noOpArrows a *> noOpArrows b

setKind :: (Identifier -> Errors HigherKind) -> Set -> Errors HigherKind
setKind resolveRef s =
    case s of
      SetStar -> pure HKCartesian
      SetType -> pure HKValue

      -- This lives in the universe of stacks *
      SetEmpty -> pure HKCartesian
      SetPair a b -> do
        (ak, bk) <- (,) <$> setKind resolveRef a <*> setKind resolveRef b
        case (ak, bk) of
          (HKType, HKType) -> pure HKType
          (HKCartesian, HKCartesian) -> pure HKCartesian
          (HKValue, HKCartesian) -> pure HKCartesian
          (HKCartesian, HKValue) -> pure HKCartesian
          (HKValue, HKValue) -> pure HKCartesian
          _ -> report (IllFormedPair s ak bk)

      SetArrow lhs rhs -> within (InTheArrow s) $ do
        (klhs, krhs) <- (,) <$> (noArrows lhs *> setKind resolveRef lhs)
                            <*> (noArrows rhs *> setKind resolveRef rhs)
        case (klhs, krhs) of
          (HKType, HKType) -> pure HKType
          (HKCartesian, HKValue) -> pure HKValue
          (HKValue, HKCartesian) -> pure HKValue
          (HKCartesian, HKCartesian) -> pure HKValue
          (HKValue, HKValue) -> pure HKValue
          _ -> report (IllFormedArrow klhs krhs)

      SetRef (Just {}) nm -> error "TODO"
      SetRef _ nm -> resolveRef nm

resolveType :: DialectSpec -> [(Identifier, HigherKind)] -> Identifier -> Errors HigherKind
resolveType ds nms nm =
    case find (\(nm', _) -> nm' == nm) nms of
      Just (_, k) -> pure k

      Nothing -> case find (\(NativeType _ nm' _) -> nm' == nm) (dsNativeTypes ds) of
                   Just {} -> pure HKValue
                   Nothing -> report (NoSuchType nm)

resolveInContext :: DialectSpec -> StratifiedContext -> Identifier -> Errors HigherKind
resolveInContext ds sc nm
  | Just (_, k) <- look (scTypedVars sc) = pure k
  | otherwise = resolveType ds [] nm
  where look = find (\(ForAll nm' _, _) -> nm' == nm)

-- | Separates the context variables out by universe they occupy and ensures its strictly stratified
stratifyContext :: DialectSpec -> Context -> Errors StratifiedContext
stratifyContext ds (Context fs) = go [] initial fs
  where
    initial = StratifiedContext ds []

    go _ ctx [] = pure ctx { scTypedVars = reverse (scTypedVars ctx) }
    go vs ctx (ForAll nm set:as) = do
      when (any (\(nm', _) -> nm' == nm) vs) $ do
        report (NameAlreadyDefined nm)
      k <- setKind (resolveType ds vs) set
      let ctx' = ctx { scTypedVars = (ForAll nm set, k):scTypedVars ctx }
      go ((nm, k):vs) ctx' as

checkValueType :: DialectSpec -> ValueType -> Errors ResolvedValueType
checkValueType ds vt@(ValueType doc ctx nm attrs) =
  within (InTheDecl (TheValueTypeDecl nm)) $ do
    let others = filter (\(ValueType _ _ nm' _) -> nm == nm') (dsValueTypes ds)
    unless (length others == 1) (report (NameAlreadyDefined nm))
    sc <- stratifyContext ds ctx
    pure (ResolvedValueType vt sc)

setFromOpSet :: OpType -> Set
setFromOpSet (OpTypeSet s) = s
setFromOpSet (OpTypeNamed _ s) = s
setFromOpSet (OpTypePair a b) = SetPair (setFromOpSet a) (setFromOpSet b)

isOnLhsOfArrow :: Identifier -> Set -> Bool
isOnLhsOfArrow nm (SetArrow a _) = mentioned nm a
isOnLhsOfArrow _ _ = False

mentioned :: Identifier -> Set -> Bool
mentioned nm (SetRef Nothing nm') = nm == nm'
mentioned nm (SetPair a b) = mentioned nm a || mentioned nm b
mentioned nm (SetArrow a b) = mentioned nm a || mentioned nm b
mentioned _ _ = False

resolveLayout :: DialectSpec -> StratifiedContext -> OpType -> Errors OpInputLayout
resolveLayout ds sc ty =
  case ty of
    OpTypeSet (SetPair a b) -> resolveLayout ds sc (OpTypePair (OpTypeSet a) (OpTypeSet b))
    OpTypePair a b -> OpCombineL <$> resolveLayout ds sc a <*> resolveLayout ds sc b
    OpTypeSet SetEmpty -> pure OpEmptyL
    OpTypeNamed nm s ->
      setKind (resolveInContext ds sc) s >>= \k ->
      case k of
        HKValue -> pure $ OpScalarL nm s
        k -> report (IllFormedNamedArgument k)
    OpTypeSet s  ->
      setKind (resolveInContext ds sc) s >>= \k ->
      case k of
        HKCartesian -> pure OpFreeL
        k -> report (IllFormedScalarArgument k)

checkOpDesc :: DialectSpec -> OpDesc -> Errors ResolvedOpDesc
checkOpDesc ds op@(OpDesc doc ctx nm (OpArrow lhs rhs) attrs) =
  within (InTheDecl (TheOpDecl nm)) $ do
    let others = filter (\(OpDesc _ _ nm' _ _) -> nm == nm') (dsOps ds)
    unless (length others == 1) (report (NameAlreadyDefined nm))

    noOpArrows lhs *> noOpArrows rhs
    sc <- stratifyContext ds ctx

    (klhs, krhs) <- (,) <$> setKind (resolveInContext ds sc) (setFromOpSet lhs)
                        <*> setKind (resolveInContext ds sc) (setFromOpSet rhs)

    -- Find any cartesian forms who end up on the left side of program
    -- values, or who are not reflected in the output.
    let needLayouts =
            map (\(ForAll nm _, _) -> nm) $
            filter (\(ForAll nm _, k) ->
                        k == HKType &&
                        (any (\(ForAll _ ty, k) -> k == HKValue && isOnLhsOfArrow nm ty) (scTypedVars sc) ||
                         not (mentioned nm (setFromOpSet rhs)))) (scTypedVars sc)

    resolvedLayout <- resolveLayout ds sc lhs

    pure (ResolvedOpDesc op sc resolvedLayout needLayouts)
