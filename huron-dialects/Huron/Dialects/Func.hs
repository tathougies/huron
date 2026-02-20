{-# LANGUAGE OverloadedStrings #-}

module Huron.Dialects.Func where

import           Huron.Compile.Analysis
import           Huron.Compile.Rewrite hiding (trace)
import           Huron.Compile.Symbols
import           Huron.Compile.Types
import           Huron.Compile.Usage
import           Huron.Parse
import           Huron.Pretty

import           Control.Applicative (asum, Const(..), empty)
import           Control.Monad.Identity (Identity, runIdentity)
import           Control.Monad.Writer (runWriterT, runWriter, lift, tell)

import           Data.Functor.Sum (Sum(..))
import qualified Data.Kind as Hs
import           Data.List (intersperse)
import           Data.Typeable ((:~:)(..))

import           Debug.Trace

import           Prettyprinter (vcat, indent)

data FuncT (args :: Hs.Type) (r :: Hs.Type)

data FuncDef pgm symbols input a where
    FuncDef :: Types (ProgramDialects pgm) (FuncT args r)
            -> pgm ((input, symbols), args) r
            -> FuncDef pgm symbols input (Value (FuncT args r))

data ModuleSig pgm a where
    ModuleSig :: SymbolName -> Typed pgm a -> ModuleSig pgm a

data Func pgm x where
    Module :: SymbolName
           -> SymbolTable (TypedSymbol pgm) a i a
           -> Func pgm (Atom i (Value (Symbols a)))

    Call   :: Func pgm (Atom (Value (FuncT args r), args) r)
    Func   :: SymbolName -> Layout (Typed pgm) args -> Layout (Typed pgm) r
           -> pgm (a, args) r
           -> Func pgm (Atom a ())

    ModuleSymbols :: Layout (ModuleSig pgm) a -> Func pgm (Type (Symbols a))

    FuncType :: Layout (Typed pgm) args -> Layout (Typed pgm) r -> Func pgm (Type (FuncT args r))

instance HasUsageAnalysis Func where
    customUsageAnalysis (Module nm syms) i o =
        trace "Usage analysis module" $
        let i' = foldrSymbols (\(TypedSymbol _ (getTopAnalysis -> DataFlowAnalysis (CombineL symInput _) _)) i' -> getChange (joinLayout symInput i')) i syms
        in (Module nm (fmapSymbols (\(TypedSymbol ty pgm) ->
                                        let DataFlowAnalysis i o = getTopAnalysis pgm
                                            a' = DataFlowAnalysis i (fmapLayout (\_ -> Const Used) o)
                                        in TypedSymbol (translateTypeLayout ty) (AnnotateProgram a' pgm)) syms), i', o)
--    customUsageAnalysis Call = (Call, _, _)
    customUsageAnalysis (Func nm argsTy resultTy body@(getTopAnalysis -> DataFlowAnalysis oldInput@(CombineL closureUsage _) oldOutput)) i o =
        (Func nm (translateTypeLayout argsTy) (translateTypeLayout resultTy)
                 (AnnotateProgram (DataFlowAnalysis oldInput (fmapLayout (\_ -> Const Used) oldOutput)) body), closureUsage, EmptyL)

    propagateInputUsages Func {} = True
    propagateInputUsages Module {} = True
    propagateInputUsages _ = False

instance HasPurity Func where
    isImpure Func {} = True
    isImpure Module {} = True
    isImpure _ = False

instance Rewritable Func where
    rewriteAtom _ _ _ (Module _ t) = Nothing
    rewriteAtom _ rewriteDialects mk (Func nm args r (RP (PrePair preContext preArgs) b PostId)) =
      Just (RewrittenAtom preContext (RProg (OneAtom (Func nm (translateTypeLayout args) (translateTypeLayout r) (mk (rcompose rewriteDialects (rbimap rewriteDialects RId (preToRProg rewriteDialects preArgs)) b))))) PostId)
    rewriteAtom ds _ mk (Func nm args r (RP PreId b PostId)) =
      Just (RewrittenAtom PreId (RProg (OneAtom(Func nm (translateTypeLayout args) (translateTypeLayout r) (mk b)))) PostId)
    rewriteAtom _ _ _ _ = Nothing

    polymorphizeAtom ds decompose pre (Func nm args r body) = (\body' -> RewrittenAtom pre (RProg (OneAtom (Func nm args r body'))) PostId) <$> decompose (PrePair pre PreId) body

instance Dialect Func where
    type DialectInterfaces Func = '[ HasSymbolTable, HasSymbol, ConcreteSyntax
                                   , PrettyOp, HasUsageAnalysis, HasPurity
                                   , Rewritable
                                   ]

    dialectName = DialectName "func"
    typeSubtypes f (ModuleSymbols a) = ModuleSymbols <$> traverseLayout (\(ModuleSig nm (Typed t)) -> ModuleSig nm . Typed <$> f t) a
    typeSubtypes f (FuncType a r) = FuncType <$> traverseLayout (\(Typed t) -> Typed <$> f t) a
                                             <*> traverseLayout (\(Typed t) -> Typed <$> f t) r

    opDescription ds (Func funcName argsLayout rLayout pgm) =
      OpDescription "func"
                    (XL AnyL)
                    (\d input mapType mkResult (Func funcName argsLayout rLayout pgm) -> do
                       argsLayout' <- traverseLayout (\(Typed t) -> mkResult OperandInfo { opNameTemplate = "arg"
                                                                                         , opNameKind = Variable
                                                                                         , opType = t }) argsLayout
                       (pgm', _) <- transfer pgm (initialProgram pgm) (CombineL input argsLayout')
                       pure (Func funcName (fmapLayout (\(Typed t) -> Typed (mapType t)) argsLayout) (fmapLayout (\(Typed t) -> Typed (mapType t)) rLayout) pgm', EmptyL))
    opDescription (ds :: DialectSet ds) (Module (SymbolName moduleName) syms) =
      OpDescription "module"
                    (XL AnyL)
                    (\d (input :: Layout f a) mapType mkResult (Module nm tbl) -> do
                       output <-
                         ScalarL <$>
                         mkResult OperandInfo
                           { opNameTemplate = VarName moduleName
                           , opNameKind = Variable
                           , opType = tyFromDialects ds (ModuleSymbols (error "TODO")) }

                       symLayout <- symbolsToLayoutA @f (\(SymbolName nm) (TypedSymbol ty pgm) ->
                                                             traverseLayout (\(Typed ty) ->
                                                                                 mkResult OperandInfo { opNameTemplate = VarName nm, opNameKind = SymbolNameKind
                                                                                                      , opType = ty }) ty) tbl

                       tbl' <- symbols (\(TypedSymbol fty pgm) -> do
                                          (pgm', fout) <- transfer pgm (initialProgram pgm) (CombineL input symLayout)
                                          pure (TypedSymbol (fmapLayout (\(Typed t) -> Typed (mapType t)) fty) pgm')) tbl
--                                          case viewType @Func @(Program ds) ds fty of
--                                            Just (FuncType argsLayout rLayout) ->  do
--                                                argsLayout' <- traverseLayout (\(Typed ty) -> mkResult OperandInfo { opNameTemplate = "arg", opNameKind = Variable
--                                                                                                                   , opType = ty }) argsLayout
--                                                (pgm', fout) <- transfer pgm (initialProgram pgm) (CombineL (CombineL input symLayout) argsLayout')
--                                                pure (FuncDef fty pgm')
--                                            _ -> error "Error") tbl

                       pure (Module nm tbl', output))

    opPrograms _ _ Call = pure Call
    opPrograms ty f (Module nm symtbl) = Module nm <$> symbols (\(TypedSymbol t p) -> TypedSymbol <$> traverseLayout (\(Typed t) -> Typed <$> ty t) t <*> f p) symtbl
    opPrograms ty f (Func nm argsLayout rLayout pgm) = Func nm <$> traverseLayout (\(Typed t) -> Typed <$> ty t) argsLayout <*> traverseLayout (\(Typed t) -> Typed <$> ty t) rLayout <*> f pgm

    opAttributes dialects f e@(Func nm argsLayout rLayout pgm) =
      withDialectsTypeable dialects
          (e <$ f (Attr "function_name" (SymbolNameAttr nm))
             <* f (Attr "arg_types" (TypeLayoutAttr dialects (translateTypeLayout argsLayout)))
             <* f (Attr "result_types" (TypeLayoutAttr dialects (translateTypeLayout rLayout))))
    opAttributes dialects f x = pure x

    typeName ModuleSymbols {} = "module"
    typeName FuncType {} = "function"

    matchDialectType ds (ModuleSymbols a) (ModuleSymbols b) =
      (\Refl -> Refl) <$> matchLayouts ds (fmapLayout (\(ModuleSig _ t) -> t) a) (fmapLayout (\(ModuleSig _ t) -> t) b)
    matchDialectType ds (FuncType a1 r1) (FuncType a2 r2) =
      (\Refl Refl -> Refl)
        <$> matchLayouts ds a1 a2
        <*> matchLayouts ds r1 r2
    matchDialectType _ _ _ = empty

instance HasSymbolTable Func where
    getSymbols (ModuleSymbols (s :: Layout (ModuleSig pgm) x)) = intoSymbolSig s
      where
        intoSymbolSig :: forall a. Layout (ModuleSig pgm) a -> SymbolSig a
        intoSymbolSig (ScalarL (ModuleSig nm _)) = SymbolSig nm

instance HasSymbol Func where
    symbolName (Func funcName _ _ _) = Just funcName
    symbolName _ = Nothing

    symbolType ds _ (Func _ args r _) = do
      l <- findDialect @Func ds
      pure (SomeLayout (ScalarL (Typed (TypeW l (FuncType args r)))))

    symbolType _ _ _ = Nothing

buildArgLayout :: [(VarName, SomeProgramType (Program ds))] -> SomeLayout (NamedAndTyped ds)
buildArgLayout [] = SomeLayout EmptyL
buildArgLayout ((VarName nm, SomeProgramType ty):xs) =
  case buildArgLayout xs of
    SomeLayout l -> SomeLayout (CombineL (ScalarL (NamedAndTyped (Identifier nm) ty)) l)

instance ConcreteSyntax Func where
    concreteSyntax =
        asum [ module_, func_ ]
      where
        argAndType = do
          nm <- varP
          token ":"
          ty <- typeP
          pure (nm, ty)
        func_ = opP "func" $ do
                  funcName <- symbolNameP
                  argNamesAndTypes <- parens (commaListP argAndType)
                  case buildArgLayout argNamesAndTypes of
                    SomeLayout argLayout -> do
                      names <- allNames
                      SomeTypedProgram regionOut region <- braces (withInputs (CombineL names argLayout) regionP)
                      pds <- parseDialects
                      pure (ParsedOp (AtomP (arrowDialect pds) IdP) (Func funcName (typesOnly argLayout) regionOut region))
        module_ = opP "module" $ do
                    modName <- symbolNameP
                    braces $ do
                      SomeSymbolTable tbl <- readSymbolTable
                      pds <- parseDialects
                      pure (ParsedOp (AtomP (arrowDialect pds) IdP) (Module modName tbl))

instance PrettyOp Func where
    prettyOp ds inputs mkResult (Module nm syms) = do
      Just l <- pure (findDialect @Func ds)
      mod <- mkResult (operand "module" (TypeW l (ModuleSymbols (runIdentity (symbolsToLayoutA (\nm (TypedSymbol ty _) -> pure (fmapLayout (\(Typed t) -> ModuleSig nm (Typed t)) ty)) syms)))))

      symL <- symbolsToLayoutA (\(SymbolName nm) (TypedSymbol ty _) ->
                                    traverseLayout (\(Typed t) -> InR <$> mkResult OperandInfo { opNameTemplate = VarName nm
                                                                                               , opNameKind = SymbolNameKind
                                                                                               , opType = t}) ty) syms

      (_, symList) <- runWriterT (symbols (\t@(TypedSymbol _ (RegionFormatter i op)) -> do
                                             fmtd <- fst <$> lift (op (CombineL (fmapLayout InL inputs) symL))
                                             tell [fmtd]
                                             pure t) syms)

      let doc = vcat [ "func.module " <> symbolNameF nm <> "{"
                     , indent 2 (vcat symList)
                     , "}" ]

      pure (doc, ScalarL (InR mod))
    prettyOp ds input mkResult (Func nm args (results :: Layout (Typed pgm) r) (RegionFormatter i pgm)) = do
      (args', argList) <- runWriterT (traverseLayout (\t@(Typed ty) -> do
                                                        n@(Const (PrintOp nm _)) <- lift $ mkResult (operand "arg" ty)
                                                        tell [formatVarName nm <> ": " <> formatProgramType ds ty]
                                                        pure (InR n)) args)
      let resOut :: Layout (Typed pgm) r
          (resOut, resList) = runWriter (traverseLayout (\t@(Typed ty) ->
                                                             tell [formatProgramType ds ty] >>
                                                             pure t) results)
          resTy = case resList of
                    [x] -> x
                    xs -> "(" <> mconcat (intersperse ", " xs) <> ")"
      (pgm', _) <- pgm (CombineL (fmapLayout InL input) args')
      let doc = vcat [ "func.func " <> symbolNameF nm <> "(" <> mconcat (intersperse ", " argList) <> ") -> " <> resTy <> " {"
                     , indent 2 pgm'
                     , "}" ]
      pure (doc, EmptyL)
