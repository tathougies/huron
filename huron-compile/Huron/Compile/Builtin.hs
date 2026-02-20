module Huron.Compile.Builtin where

import Huron.Compile.Analysis
import Huron.Compile.Rewrite
import Huron.Compile.Types

import Data.Maybe (isJust)
import Data.Typeable ((:~:)(Refl), eqT)

data CastedProgram prg a b where
    CastedProgram :: Layout (Typed prg) a -> RProg prg a b -> Cast prg b c -> CastedProgram prg a c
type instance ProgramDialects (CastedProgram prg) = ProgramDialects prg

data Cast prg b c where
    Cast :: Layout (Typed prg) b -> Layout (Typed prg) c -> Cast prg b c

type ResolveCastDialects ds = DialectLocations '[BuiltinP, Compose, ArrowP] ds

resolveCasts :: forall ds a b. DialectSet ds -> ResolveCastDialects ds
             -> Layout (Typed (Program ds)) a -> Program ds a b -> Program ds a b
resolveCasts ds resolveDialects input p =
    fromRProg resolveDialects $ resolveCasted casted
  where
    resolveCasted :: forall a b. CastedProgram (Program ds) a b -> RProg (Program ds) a b
    resolveCasted (CastedProgram _ prog (Cast a b))
      | Just Refl <- matchLayouts ds a b = prog
      | otherwise = rcompose resolveDialects prog (RProg (AtomP (builtinDialect resolveDialects) (UnrealizedConversionCast b)))

    casted = cataProgram ds id (\(Analyzed (AddAnalysis (TP i o) _) _) l@(getDialectFromSet ds -> Dict) (d :: d (CastedProgram (Program ds)) (Atom x y)) ->
                                    case matchLocated (builtinDialect resolveDialects) l of
                                      Just Refl ->
                                          case d of
                                            UnrealizedConversionCast into -> CastedProgram i RId (Cast i (translateTypeLayout into))
                                      Nothing
                                        | Just Refl <- eqT @d @Compose,
                                          ComposeP g'@(CastedProgram gType g (Cast go gb)) (CastedProgram fType f fCast) <- d ->
                                            -- If go == fType, then just compose
                                            case matchLayouts ds go fType of
                                              Just Refl ->
                                                  CastedProgram gType (rcompose resolveDialects g f) fCast
                                              Nothing   ->
                                                  CastedProgram gType (rcompose resolveDialects (resolveCasted g') f) fCast
                                        | Just Refl <- eqT @d @StrongP,
                                          BimapP (CastedProgram xType x (Cast xo xb)) (CastedProgram yType y (Cast yo yb)) <- d ->
                                            CastedProgram (CombineL xType yType) (rbimap (AddToSet l resolveDialects) x y) (Cast (CombineL xo yo) (CombineL xb yb))
                                        | otherwise -> CastedProgram i (RProg (AtomP l (fmapProgram id (fromRProg resolveDialects . resolveCasted) d))) (Cast o o)
                               ) typed

    (typed, _) = annotateProgTypes input ds (startAnalysis ds p)
-- 
-- data ComposeBuilder from to
--     = ComposeBuilder
--     { buildCompose :: forall a b. from a b -> from b c -> Compose from a c
--     , buildCombine :: from a b -> from c d -> Combined 
--     , buildAny :: forall a b. from a b -> to a b
--     }
-- 
-- composePrinciple :: forall d ds p p' a b
--                   . DialectSet ds -> Located ds d
--                  -> d p (Atom a b)
--                  -> Maybe (ComposeBuilder p p' -> d p' (Atom a b))
-- composePrinciple ds (getDialectFromSet ds -> Dict) p
--   | Just Refl <- eqT @d @Compose =
--       case p of
--         ComposeP g f ->
--           Just $ \ComposeBuilder { buildCompose = x } -> x g f
--   | Just Refl <- eqT @d @Strong  = _
--   | Just Dict <- queryInterface @Rewrite (Proxy @d) = _
--   | otherwise = Nothing
-- 
--                            (p' a b -> p a b)
-- (p' a b -> p' b c -> Composition p a c)
-- (p' a b -> p' c d -> p (a, c) (b, d))
