{-# LANGUAGE OverloadedStrings #-}

module Huron.Dialects.StructuredControlFlow where

import Huron.Compile.Types
import Huron.Compile.Rewrite hiding (trace)
import Huron.Compile.Usage
import Huron.Parse

import Control.Applicative (optional, asum, (<|>), empty)

import Data.Maybe (fromMaybe)
import Data.Typeable

import Debug.Trace (trace)

data ConditionT
data StructuredControlFlow pgm x where
    ForP :: Types (ProgramDialects pgm) index
         -> pgm (Value index, (args, consts)) args
         -> StructuredControlFlow pgm (Atom (((Value index, Value index), Value index), (args, consts)) args)

    WhileP :: Layout (Typed pgm) args -> Layout (Typed pgm) res
           -> pgm (args, consts) (Value ConditionT, res)
           -> pgm (res, consts) args
           -> StructuredControlFlow pgm (Atom (args, consts) res)

    YieldP :: Layout (Typed pgm) a -> StructuredControlFlow pgm (Atom a a)
    ConditionP :: Types (ProgramDialects pgm) bool -> Layout (Typed pgm) res -> StructuredControlFlow pgm (Atom (Value bool, res) (Value ConditionT, res))

    ConditionT :: StructuredControlFlow pgm (Type ConditionT)

yieldTerminator :: DialectSet ds -> RequiredParseDialects ds -> Located ds StructuredControlFlow -> Layout (Typed (Program ds)) r -> Terminator StructuredControlFlow (Program ds) r
yieldTerminator ds pds t argLayout =
    Terminator (\case { YieldP yieldLayout -> matchLayouts ds yieldLayout argLayout ; _ -> Nothing })
               (case argLayout of
                  EmptyL -> \_ -> pure (AtomP (composeDialect pds) (ComposeP (AtomP (cartesianDialect pds) EmptyP) (AtomP t (YieldP EmptyL))))
                  _ -> \_ -> fail "scf block that has non empty arguments must have an explicit yield")

conditionTerminator :: DialectSet ds ->Layout (Typed (Program ds)) r -> Terminator StructuredControlFlow (Program ds) (Value ConditionT, r)
conditionTerminator ds resLayout =
    Terminator (\case { ConditionP _ cLayout | Just Refl <- matchLayouts ds cLayout resLayout -> Just Refl ; _ -> Nothing })
               (\_ -> fail "scf.condition must be explicit")

instance HasPurity StructuredControlFlow where
    isImpure ForP {} = True -- TODO check internally
    isImpure WhileP {} = True
    isImpure _ = False

data ResolvedIterArgs ds i where
    ResolvedIterArgs :: Layout (NamedAndTyped ds) a
                     -> Program ds i a
                     -> ResolvedIterArgs ds i

resolveArgs :: HuronParser p ds d i
            => [(VarName, SomeOperand (Program ds) i)] -> [SomeProgramType (Program ds)]
            -> p (ResolvedIterArgs ds i)
resolveArgs [] [] = parseDialects >>= \pds -> pure (ResolvedIterArgs EmptyL (AtomP (cartesianDialect pds) EmptyP))
resolveArgs ((VarName nm, SomeOperand actTy var):nms) (SomeProgramType expTy:tys) = do
  ResolvedIterArgs restLayout restProgram <- resolveArgs nms tys
  ds <- allDialects
  pds <- parseDialects
  Refl <- matchType ds actTy expTy
  pure (ResolvedIterArgs (CombineL (ScalarL (NamedAndTyped (Identifier nm) actTy)) restLayout)
                         (AtomP (composeDialect pds)
                          (ComposeP (AtomP (cartesianDialect pds) BroadcastP)
                           (AtomP (strongDialect pds)
                            (BimapP var restProgram)))))
resolveArgs _ _ = fail "Mismatched number of arguments and types in iter_args"

resolveYield :: HuronParser p ds d i
             => [SomeOperand (Program ds) i] -> [SomeProgramType (Program ds)]
             -> p (SomeTypedProgram (Program ds) i)
resolveYield [] [] = do
  pds <- parseDialects
  pure (SomeTypedProgram EmptyL (AtomP (cartesianDialect pds) EmptyP))
resolveYield (SomeOperand varTy var:vars) (SomeProgramType expTy:tys) = do
  ds <- allDialects
  pds <- parseDialects
  Refl <- matchType ds varTy expTy
  SomeTypedProgram varsTy vars' <- resolveYield vars tys
  pure (SomeTypedProgram (CombineL (ScalarL (Typed expTy)) varsTy)
        (AtomP (composeDialect pds)
         (ComposeP (AtomP (cartesianDialect pds) BroadcastP)
          (AtomP (strongDialect pds)
           (BimapP var vars')))))
resolveYield _ _ = fail "Mismatched number of arguments and types in yield"


instance ConcreteSyntax StructuredControlFlow where
    concreteSyntax = asum [ for_, while_, yield_, condition_ ]
      where
        for_, yield_, condition_, while_, varYield, emptyYield :: forall p ds i. HuronParser p ds StructuredControlFlow i => p (ParsedOp ds StructuredControlFlow i)
        emptyCond, varCond :: forall p ds i. HuronParser p ds StructuredControlFlow i => SomeOperand (Program ds) i -> p (ParsedOp ds StructuredControlFlow i)

        yield_ = opP "yield" (varYield <|> emptyYield)
        condition_ = opP "condition" $ do
                       ds <- allDialects
                       cond <-
                         parens $ do
                           SomeOperand condType condVar <- resolvedVarP <* advanceToken
                           token ":"
                           SomeProgramType expCondType <- typeP
                           Refl <- matchType ds condType expCondType
                           pure (SomeOperand condType condVar)
                       varCond cond <|> emptyCond cond

        emptyYield = do
          pds <- parseDialects
          pure (ParsedOp (AtomP (cartesianDialect pds) EmptyP)
                         (YieldP EmptyL))

        varYield = do
          vars <- sepBy comma resolvedVarP
          token ":"
          tys <- sepBy comma typeP

          SomeTypedProgram argType mkArgs <- resolveYield vars tys
          pure (ParsedOp mkArgs (YieldP argType))

        emptyCond (SomeOperand condType cond) = do
          pds <- parseDialects
          pure (ParsedOp (AtomP (composeDialect pds)
                          (ComposeP (AtomP (cartesianDialect pds) BroadcastP)
                           (AtomP (strongDialect pds) (BimapP cond (AtomP (cartesianDialect pds) EmptyP)))))
                (ConditionP condType EmptyL))

        varCond (SomeOperand condType cond) = do
          vars <- sepBy comma resolvedVarP
          token ":"
          tys <- sepBy comma typeP

          SomeTypedProgram argType mkArgs <- resolveYield vars tys

          pds <- parseDialects
          pure (ParsedOp (AtomP (composeDialect pds)
                          (ComposeP (AtomP (cartesianDialect pds) BroadcastP)
                           (AtomP (strongDialect pds) (BimapP cond mkArgs))))
                (ConditionP condType argType))

        while_ = opP "while" $ do
                   iterArgs <- parens (sepBy1 comma ((,) <$> (varP <* advanceToken <* token "=") <*> (resolvedVarP <* advanceToken)))
                   token ":"
                   iterArgTypes <- parens (sepBy1 comma typeP)
                   token "->"
                   conditionTypes <- layoutP

                   ResolvedIterArgs argType mkArgs <- resolveArgs iterArgs iterArgTypes
                   SomeLayout resType <- pure (mkLayoutFromList (fmap (\(SomeProgramType (t :: Types ds a)) -> SomeLayout (ScalarL (Typed t :: Typed (Program ds) (Value a)))) conditionTypes))

                   d <- thisDialect
                   pds <- parseDialects
                   ds <- allDialects
                   names <- allNames
                   conditionP <- withInputs (CombineL argType names) (braces (regionWithTerminatorP d (conditionTerminator ds resType)))
                   token "do"
                   conditionNames <- parens (sepByMatched conditionTypes comma (varP <* advanceToken))

                   SomeLayout resLayout <- pure (mkLayoutFromList (fmap (\(VarName nm, SomeProgramType t) -> SomeLayout (ScalarL (NamedAndTyped (Identifier nm) t))) conditionNames))
                   Refl <- matchLayouts ds resType (typesOnly resLayout)
                   bodyP <- withInputs (CombineL resLayout names) (braces (regionWithTerminatorP d (yieldTerminator ds pds d (typesOnly argType))))

                   pure (ParsedOp (AtomP (composeDialect pds)
                                   (ComposeP (AtomP (cartesianDialect pds) BroadcastP)
                                    (AtomP (strongDialect pds)
                                     (BimapP mkArgs (AtomP (arrowDialect pds) IdP)))))
                         (WhileP (typesOnly argType) resType conditionP bodyP))

        for_ = opP "for" $ do
                 VarName indexName <- varP
                 advanceToken
                 token "="
                 SomeOperand startType startVar <- resolvedVarP
                 advanceToken
                 token "to"
                 SomeOperand endType endVar <- resolvedVarP
                 advanceToken
                 token "step"
                 SomeOperand stepType stepVar <- resolvedVarP
                 advanceToken

                 ds <- allDialects
                 pds <- parseDialects
                 Refl <- trace ("Match " ++ dumpType ds startType ++ " and " ++ dumpType ds endType) $ matchType ds startType endType
                 Refl <- trace ("Match " ++ dumpType ds startType ++ " and " ++ dumpType ds stepType) $ matchType ds startType stepType

                 ResolvedIterArgs argType getArgs <-
                     fmap (fromMaybe (ResolvedIterArgs EmptyL (AtomP (cartesianDialect pds) EmptyP))) .
                     optional $ do
                       token "iter_args"
                       nms <- parens (sepBy comma ((,) <$> (varP <* advanceToken <* token "=") <*> (resolvedVarP <* advanceToken)))
                       token "->"
                       types <- parens (sepBy comma typeP)

                       resolveArgs nms types

                 names <- allNames
                 d <- thisDialect
                 withInputs (CombineL (ScalarL (NamedAndTyped (Identifier indexName) startType)) (CombineL argType names)) $ do
                   regionBody <- braces (regionWithTerminatorP d (yieldTerminator ds pds d (typesOnly argType)))

                   pure (ParsedOp (AtomP (composeDialect pds)
                                   (ComposeP
                                    (AtomP (cartesianDialect pds) BroadcastP)
                                    (AtomP (strongDialect pds)
                                     (BimapP
                                      (AtomP (composeDialect pds)
                                       (ComposeP
                                        (AtomP (cartesianDialect pds) BroadcastP)
                                        (AtomP (strongDialect pds)
                                         (BimapP
                                          (AtomP (composeDialect pds)
                                           (ComposeP (AtomP (cartesianDialect pds) BroadcastP)
                                            (AtomP (strongDialect pds)
                                             (BimapP startVar endVar))))
                                          stepVar))))
                                      (AtomP (composeDialect pds)
                                       (ComposeP (AtomP (cartesianDialect pds) BroadcastP)
                                        (AtomP (strongDialect pds)
                                         (BimapP getArgs (AtomP (arrowDialect pds) IdP)))))))))
                         (ForP startType regionBody))

instance Dialect StructuredControlFlow where
    type DialectInterfaces StructuredControlFlow = '[HasPurity, ConcreteSyntax]

    dialectName = "scf"

    typeName ConditionT = "condition"
    typeSubtypes _ ConditionT = pure ConditionT

    matchDialectType _ ConditionT ConditionT = pure Refl
    matchDialectType _ _ _ = empty

    opPrograms fTy fProg (ForP indexTy body) = ForP <$> fTy indexTy <*> fProg body
    opPrograms fTy fProg (WhileP argTy resTy cond body) = WhileP <$> traverseLayout (\(Typed t) -> Typed <$> fTy t) argTy <*> traverseLayout (\(Typed t) -> Typed <$> fTy t) resTy <*> fProg cond <*> fProg body
    opPrograms fTy _ (YieldP ty) = YieldP <$> traverseLayout (\(Typed t) -> Typed <$> fTy t) ty
    opPrograms fTy _ (ConditionP boolTy resTy) = ConditionP <$> fTy boolTy <*> traverseLayout (\(Typed t) -> Typed <$> fTy t) resTy

    opDescription _ (YieldP ty) =
        OpDescription "yield" (mkInputLayout (fmapLayout (\(Typed t) -> operand "x" t) ty))
                      (\d any mapType mkResult (YieldP ty') -> pure (YieldP (fmapLayout (\(Typed t) -> Typed (mapType t)) ty'), any))
    opDescription _ (ConditionP ty resTy) =
        OpDescription "condition" (CombineL (ScalarL (operand "bool" ty)) (mkInputLayout (fmapLayout (\(Typed t) -> operand "res" t) resTy)))
          (\d (CombineL _ res) mapType mkResult (ConditionP ty resTy) -> do
             r <- mkResult (operand "condition" (TypeW d ConditionT))
             pure (ConditionP (mapType ty) (fmapLayout (\(Typed t) -> Typed (mapType t)) resTy), CombineL (ScalarL r) res))
    opDescription _ (ForP indexTy body) =
        OpDescription "for" (CombineL (CombineL (CombineL (ScalarL (operand "start" indexTy)) (ScalarL (operand "end" indexTy))) (ScalarL (operand "step" indexTy))) (CombineL (XL AnyL) (XL AnyL)))
                      (\d (CombineL (CombineL (CombineL from to) step) (CombineL args consts))
                        mapType mkResult (ForP indexTy' body') -> do
                         index <- mkResult OperandInfo { opNameTemplate = "i", opNameKind = Variable, opType = indexTy }
                         let indexTy'' = mapType indexTy'
                         (body'', bodyOut) <- transfer body' (initialProgram body') (CombineL (ScalarL index) (CombineL args consts))
                         pure (ForP indexTy'' body'', bodyOut))
    opDescription _ (WhileP argTy resTy cond body) =
        OpDescription "while" (CombineL (mkInputLayout (fmapLayout (\(Typed t) -> operand "arg" t) argTy)) (XL AnyL))
                      (\d (CombineL args consts) mapType _ (WhileP argTy resTy cond body) -> do
                         (cond', condOut) <- transfer cond (initialProgram cond) (CombineL args consts)
                         case condOut of
                           CombineL _ args' -> do
                             (body', bodyOut) <- transfer body (initialProgram body) (CombineL args' consts)
                             pure (WhileP (fmapLayout (\(Typed t) -> Typed (mapType t)) argTy) (fmapLayout (\(Typed t) -> Typed (mapType t)) resTy) cond' body', args'))
