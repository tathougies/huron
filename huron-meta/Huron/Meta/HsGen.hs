{-# LANGUAGE OverloadedStrings #-}

-- | Generate Haskell (TH) from the gen definitions
module Huron.Meta.HsGen where

import           Huron.Meta.Check
import           Huron.Meta.Grammar
import           Huron.Meta.Types

import           Control.Arrow ((***))

import           Data.Char (toUpper)
import           Data.Foldable (find)
import qualified Data.Text as T
import           Data.Traversable (forM)

import           Language.Haskell.Meta (parseType)
import           Language.Haskell.TH

hsValueName :: Identifier -> String
hsValueName (Identifier i) =
    map (\c -> if c == '-' then '_' else c) (T.unpack i)

hsName :: Identifier -> String
hsName i =
    let t = hsValueName i
    in case t of
         [] -> error "impossible"
         c:cs -> toUpper c:cs

hsTypeName :: Identifier -> String
hsTypeName i = hsName i <> "Type"

hsTypeWName :: Identifier -> String
hsTypeWName i = hsName i <> "W"

hsDialectName :: Identifier -> Name
hsDialectName = mkName . hsName

injectType :: StratifiedContext -> (Type -> Type -> Type) -> Set -> Type
injectType ctx arr (SetPair a b) = TupleT 2 `AppT` injectType ctx arr a `AppT` injectType ctx arr b
injectType ctx arr SetEmpty = TupleT 0
injectType ctx arr (SetArrow a b) = arr (injectType ctx arr a) (injectType ctx arr b)
injectType ctx _ SetStar = StarT
injectType ctx _ SetType = StarT
--injectType ctx arr (SetValue a) = AppT (ConT (mkName "Value")) (injectType ctx arr a)
injectType ctx _ (SetRef Just{} _) = error "TODO"
injectType ctx arr (SetRef Nothing t)
  | Just (_, k) <- find (\(ForAll nm _, _) -> nm == t) (scTypedVars ctx) =
      case k of
        HKValue -> VarT (mkName (hsValueName t))
        HKCartesian -> VarT (mkName (hsValueName t))
        _ -> error "Could not refer"
  | Just nt <- find (\(NativeType _ nm _) -> nm == t) (dsNativeTypes (scDialect ctx)) = nativeTypeHaskell nt
  | otherwise = ConT (mkName (hsTypeName t))

nativeTypeHaskell :: NativeType -> Type
nativeTypeHaskell (NativeType _ nm attrs)
  | Just v <- lookupAttr "haskell" attrs =
      case parseType (renderTokens v) of
        Left e -> error ("Could not parse type: " ++ e)
        Right ty -> ty
  | otherwise = ConT (mkName (hsName nm))

typeArrow a b = ArrowT `AppT` a `AppT` b

defineDialect :: Quote q => ResolvedDialect -> q [Dec]
defineDialect rd = do
  let ds = rdBase rd
      nm = hsDialectName (dsName ds)
      pgm = mkName "pgm"
      pgmTy = AppT (ConT nm) (VarT pgm)
      atom a b = AppT (AppT (ConT (mkName "Atom")) a) b
      typeMark a = AppT (ConT (mkName "HuronType")) a

      pgmArr a b = ConT pgm `AppT` a `AppT` b

  opCons <-
      forM (rdOps rd) $ \(ResolvedOpDesc (OpDesc doc args nm (OpArrow lhs rhs) attrs) sc needsLayout _) -> do
        let conName = mkName (hsName nm)
            fields = map (\(ForAll nm s) ->
                              case s of
                                SetArrow a b -> pgmArr (injectType sc pgmArr a) (injectType sc pgmArr b)
                                SetType -> ConT (mkName "Types") `AppT` (ConT (mkName "ProgramDialects") `AppT` VarT (mkName "pgm")) `AppT` VarT (mkName (hsValueName nm))
                                _ -> error "TODO") (scValueVars sc)
            base = GadtC [conName] (map ((,) (Bang NoSourceUnpackedness NoSourceStrictness)) fields)
                         (AppT pgmTy (atom (injectType sc pgmArr (setFromOpSet lhs)) (injectType sc pgmArr (setFromOpSet rhs))))

            typeVars = map (\(ForAll nm s) -> KindedTV (mkName (hsValueName nm)) SpecifiedSpec (injectType sc  typeArrow s)) (scTypeVars sc)

        case typeVars of
          [] -> pure base
          vs -> pure (ForallC vs [] base)
  (tyDatas, tyCons) <-
      fmap unzip <$>
      forM (rdValueTypes rd) $ \(ResolvedValueType (ValueType doc args nm attrs) sc) -> do
        let conName = mkName (hsName nm <> "W") -- Witness constructor for type
            tyName = mkName (hsTypeName nm) -- Actual name of type
            fieldName a = mkName (hsValueName nm <> "_" <> hsValueName a)
            dataFields = map (\(nm, ty) -> (nm, Bang NoSourceUnpackedness NoSourceStrictness, ty)) fields
            fields = map (\(ForAll fieldNm ty) -> (mkName (hsValueName nm <> "_" <> hsValueName fieldNm) , injectType sc typeArrow ty)) (scValueVars sc)
        pure ( DataD [] tyName [] Nothing [RecC tyName dataFields] []
             , GadtC [conName] [(Bang NoSourceUnpackedness NoSourceStrictness, ConT tyName)] (AppT pgmTy (typeMark (ConT tyName))))

  pure $ mconcat [ tyDatas
                 , [ DataD [] nm [PlainTV pgm BndrReq, PlainTV (mkName "x") BndrReq] Nothing
                               (opCons ++ tyCons) [] ] ]

buildLayout :: StratifiedContext -> OpInputLayout -> Exp
buildLayout sc OpFreeL = ConE (mkName "XL") `AppE` ConE (mkName "AnyL")
buildLayout sc (OpCombineL a b) = ConE (mkName "CombineL") `AppE` buildLayout sc a `AppE` buildLayout sc b
buildLayout sc (OpScalarL (Identifier nm) e) = ConE (mkName "ScalarL") `AppE` (VarE (mkName "operand") `AppE` LitE (StringL (T.unpack nm)) `AppE` buildWitness sc e)
buildLayout sc OpEmptyL = ConE (mkName "EmptyL")

buildWitness :: StratifiedContext -> Set -> Exp
buildWitness sc (SetRef Nothing nm) = VarE (mkName (hsValueName nm))
buildWitness _ s = error ("impossible: " ++ show s)

declDialect :: Quote q => ResolvedDialect -> q [Dec]
declDialect rd = do
  let ds = rdBase rd
      nm = hsDialectName (dsName ds)
      Identifier dName = dsName ds
      eqCatchAll = [Match WildP (NormalB (ConE (mkName "False"))) []]

  typeDesc <- newName "typeDesc"
  a <- newName "a"
  b <- newName "b"
  op <- newName "op"
  f <- newName "f"
  fTy <- newName "fTy"

  ((tyNameClauses, tyDescClauses), tyMatchClauses) <-
    fmap ((unzip *** id) . unzip) <$>
    forM (rdValueTypes rd) $ \(ResolvedValueType (ValueType doc args nm attrs) _) -> do
      let singleClause p b = Match (conP p) b []
          conP p = ConP (mkName (hsTypeWName nm)) [] [p]
          Identifier nmTxt = nm
      x <- newName "x"
      y <- newName "y"
      pure (( singleClause WildP (NormalB (LitE (StringL (T.unpack nmTxt))))
            , singleClause (VarP x) (NormalB (VarE x)) )
           , Match (TupP [conP (VarP x), conP (VarP y)]) (NormalB (InfixE (Just (VarE x)) (VarE (mkName "==")) (Just (VarE y)))) [])

  (opProgramClauses, descClauses) <-
    fmap unzip <$>
    forM (rdOps rd) $ \(ResolvedOpDesc (OpDesc doc args nm (OpArrow lhs rhs) attrs) sc layout needsLayout) -> do
      let con = mkName (hsName nm)
          Identifier nmTxt = nm
      (rawFieldPats, (fieldPats, fieldMaps)) <-
          fmap ((id *** unzip) . unzip) <$>
          forM (scValueVars sc) $ \(ForAll nm s) -> do
            nm' <- newName (hsValueName nm)
            let hsNm = mkName (hsValueName nm)
            case s of
              SetArrow {} ->
                pure (VarP hsNm, (VarP nm', AppE (VarE f) (VarE nm')))
              SetType -> pure (VarP hsNm, (VarP nm', AppE (VarE fTy) (VarE nm')))
              _ -> pure (VarP hsNm, (VarP nm', AppE (VarE (mkName "pure")) (VarE nm')))

      let rebuilt = foldl (\f x -> InfixE (Just f) (VarE (mkName "<*>")) (Just x)) (VarE (mkName "pure") `AppE` ConE con) fieldMaps
          opdesc = ConE (mkName "OpDescription") `AppE` (LitE (StringL (T.unpack nmTxt))) `AppE` buildLayout sc layout
      pure ( Match (ConP con [] fieldPats) (NormalB rebuilt) []
           , Match (ConP con [] rawFieldPats) (NormalB opdesc) [])

  pure [InstanceD Nothing [] (AppT (ConT (mkName "Dialect")) (ConT nm))
               [ TySynInstD (TySynEqn Nothing (AppT (ConT (mkName "DialectInterfaces")) (ConT nm))
                                      PromotedNilT)

               , FunD (mkName "dialectName") [Clause [] (NormalB (LitE (StringL (T.unpack dName)))) []]

               , FunD (mkName "typeName") [Clause [VarP typeDesc] (NormalB (CaseE (VarE typeDesc) tyNameClauses)) []]
               , FunD (mkName "typeDescriptor") [Clause [VarP typeDesc] (NormalB (CaseE (VarE typeDesc) tyDescClauses)) []]

               -- TODO typeSubtypes

               , FunD (mkName "matchDialectTypes") [Clause [VarP a, VarP b] (NormalB (CaseE (TupE [Just $ VarE a, Just $ VarE b]) (tyMatchClauses ++ eqCatchAll))) []]

                 -- opDescription has to 
               , FunD (mkName "opDescription") [Clause [VarP op] (NormalB (CaseE (VarE op) descClauses)) []]

               , FunD (mkName "opPrograms") [Clause [VarP fTy, VarP f, VarP op] (NormalB (CaseE (VarE op) opProgramClauses)) []]
               ]]
