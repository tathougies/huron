{-# LANGUAGE UndecidableInstances #-}

module Huron.Compile.Rewrite where

import Huron.Compile.Types

import Control.Monad.Identity (runIdentity)

import Data.Proxy (Proxy(..))
import Data.Typeable ((:~:)(Refl), eqT)

import qualified Debug.Trace as Trace

trace :: String -> a -> a
trace _ x = x
--trace = Trace.trace

data RewrittenProgram (ds :: [DialectKind]) a b where
    RP :: Pre a b -> RProg (Program ds) b c -> Post c d -> RewrittenProgram ds a d
type instance ProgramDialects (RewrittenProgram ds) = ds

data PreRewrite ds a b where
    PR :: Pre a b -> RProg (AtomG (PreRewrite ds)) b c -> Post c d -> PreRewrite ds a d
type instance ProgramDialects (PreRewrite ds) = ds

data RProg prg a b where
    RId :: RProg prg a a
    RProg :: prg a b -> RProg prg a b
type instance ProgramDialects (RProg prg) = ProgramDialects prg

data Pre a b where
    PreDropFst :: Pre b b' -> Pre (a, b) b'
    PreDropSnd :: Pre a a' -> Pre (a, b) a'

    PrePair    :: Pre a b -> Pre c d -> Pre (a, c) (b, d)
    PreEmpty   :: Pre a ()

    PreId :: Pre a a

prePair :: Pre a b -> Pre c d -> Pre (a, c) (b, d)
prePair PreId PreId = PreId
prePair a b = PrePair a b

postPair :: Post a b -> Post c d -> Post (a, c) (b, d)
postPair PostId PostId = PostId
postPair a b = PostPair a b

data Post a b where
    PostFstOnly :: Post a a' -> Post a (a', b)
    PostSndOnly :: Post b b' -> Post b (a, b')
    PostPair :: Post a b -> Post c d -> Post (a, c) (b, d)
    PostId :: Post a a

    PostUnused   :: Post a b

deriving instance Show (Pre a b)
deriving instance Show (Post a b)

type RewriteDialects ds = DialectLocations '[StrongP, ArrowP, Compose, CartesianP] ds

asProgram :: Located ds ArrowP -> RProg (Program ds) a b -> Program ds a b
asProgram p RId = AtomP p IdP
asProgram _ (RProg x) = x

rewriteCartesian :: DialectSet ds -> RewriteDialects ds -> CartesianP (RewrittenProgram ds) (Atom a b) -> RewrittenProgram ds a b
rewriteCartesian ds rewriteDialects SndP = RP (PreDropFst PreId) RId PostId
rewriteCartesian ds rewriteDialects FstP = RP (PreDropSnd PreId) RId PostId
rewriteCartesian ds rewriteDialects BroadcastP = RP PreId (RProg (AtomP (cartesianDialect rewriteDialects) BroadcastP)) PostId

rewriteStrong :: forall ds a b. RewriteDialects ds
              -> StrongP (RewrittenProgram ds) (Atom a b) -> RewrittenProgram ds a b
rewriteStrong ds (BimapP (RP (preA :: Pre apre apre') a (postA :: Post apost apost')) (RP (preB :: Pre bpre bpre') b (postB :: Post bpost bpost'))) =
  case (postA, postB) of
    (PostId, PostId) -> complete PostId
    (PostUnused, PostUnused) -> RP PreEmpty RId PostUnused
    (PostUnused, _) -> RP (PreDropFst preB) b (PostSndOnly postB)
    (_, PostUnused) -> RP (PreDropSnd preA) a (PostFstOnly postA)
    (_, _) -> complete (PostPair postA postB)

  where
    complete :: Post (apost, bpost) (apost', bpost') -> RewrittenProgram ds (apre, bpre) (apost', bpost')
    complete post' = RP pre' p post'

    p :: RProg (Program ds) (apre', bpre') (apost, bpost)
    p = case (a, b) of
          (RId, RId) -> RId
          _ -> RProg (AtomP (strongDialect ds) (BimapP (asProgram (arrowDialect ds) a) (asProgram (arrowDialect ds) b)))

    pre' :: Pre (apre, bpre) (apre', bpre')
    pre' = case (preA, preB) of
             (PreId, PreId) -> PreId
             _ -> PrePair preA preB


proveComposition :: forall ds b c d. RewriteDialects ds -> Post b c -> Pre c d -> Maybe (RProg (Program ds) b d)
proveComposition ds _ PreEmpty = Just (RProg (AtomP (cartesianDialect ds) EmptyP))
proveComposition ds (PostFstOnly a) (PreDropSnd b) = proveComposition ds a b
proveComposition ds (PostFstOnly a) (PrePair b c) = do
  f <- proveComposition ds a b
  g <- proveComposition ds PostUnused c
  pure (rcompose ds (RProg (AtomP (cartesianDialect ds) BroadcastP)) (rbimap ds f g))
proveComposition ds (PostSndOnly a) (PreDropFst b) = proveComposition ds a b
proveComposition ds (PostSndOnly a) (PrePair b c) = do
  f <- proveComposition ds PostUnused b
  g <- proveComposition ds a c
  pure (rcompose ds (RProg (AtomP (cartesianDialect ds) BroadcastP)) (rbimap ds f g))
proveComposition ds (PostPair a b) (PreDropFst f) = do
  g <- proveComposition ds b f
  pure (rcompose ds (RProg (AtomP (cartesianDialect ds) SndP)) g)
proveComposition ds (PostPair a b) PreId = do
  f <- proveComposition ds a PreId
  g <- proveComposition ds b PreId
  pure (rbimap ds f g)
proveComposition ds PostUnused (PrePair (a :: Pre fa fb) (b :: Pre ga gb)) = do
  f <- proveComposition ds (PostUnused :: Post () fa) a
  g <- proveComposition ds (PostUnused :: Post () ga) b
  pure (rcompose ds (RProg (AtomP (cartesianDialect ds) EmptyP)) (rcompose ds (RProg (AtomP (cartesianDialect ds) BroadcastP)) (rbimap ds f g)))
proveComposition ds PostId PreId           = Just RId
proveComposition ds PostId b = Just (RProg (preToProgram ds b))
--proveComposition ds PostUnused PreEmpty    = Just RId
proveComposition ds (PostPair a b) (PreDropSnd f) = do
  f' <- proveComposition ds a f
  pure (rcompose ds (RProg (AtomP (cartesianDialect ds) FstP)) f')
proveComposition ds (PostPair a b) (PreDropFst f) = do
  f' <- proveComposition ds b f
  pure (rcompose ds (RProg (AtomP (cartesianDialect ds) SndP)) f')
proveComposition ds (PostPair a b) (PrePair c d) = do
  g <- proveComposition ds a c
  f <- proveComposition ds b d
  case (g, f) of
    (RId, RId) -> pure RId
    _ -> pure (RProg (AtomP (strongDialect ds) (BimapP (asProgram (arrowDialect ds) g) (asProgram (arrowDialect ds) f))))
proveComposition _ a b = trace ("Fails at pre :" ++ show a ++ " post: " ++ show b) Nothing

rewriteCompose :: forall ds a b. DialectSet ds -> RewriteDialects ds
               -> Compose (RewrittenProgram ds) (Atom a b) -> RewrittenProgram ds a b
rewriteCompose _ _ (ComposeP (RP PreId RId PostId) b) = b
rewriteCompose _ _ (ComposeP a (RP PreId RId PostId)) = a
rewriteCompose dialects ds (ComposeP (RP preA a postA) (RP preB b postB)) =
  case trace ("Prove compsoition " ++ show postA ++ " AND " ++ show preB ++ " pre: " ++ show preA ++ " post: " ++ show postB ++ "\n  a: " ++
              dumpProgram dialects (asProgram (arrowDialect ds) a) ++ "\n  b: " ++ dumpProgram dialects (asProgram (arrowDialect ds) b))  (proveComposition ds postA preB) of
    Just p ->
        RP preA (rcompose ds (rcompose ds a p) b) postB
    Nothing -> error "Could not compose... TODO add unrealized cast"

rcompose :: forall ds a b c locs. KnownLocation (Locate Compose locs) => DialectLocations locs ds -> RProg (Program ds) a b -> RProg (Program ds) b c -> RProg (Program ds) a c
rcompose _ RId r = r
rcompose _ r RId = r
rcompose ds (RProg a) (RProg b) = RProg (AtomP (composeDialect ds) (ComposeP a b))

rbimap :: (KnownLocation (Locate StrongP locs), KnownLocation (Locate ArrowP locs)) => DialectLocations locs ds -> RProg (Program ds) a c -> RProg (Program ds) b d -> RProg (Program ds) (a, b) (c, d)
rbimap _ RId RId = RId
rbimap ds x y = RProg (AtomP (strongDialect ds) (BimapP (fromRProg ds x) (fromRProg ds y)))

fromRProg :: KnownLocation (Locate ArrowP locs) => DialectLocations locs ds -> RProg (Program ds) a b -> Program ds a b
fromRProg ds RId = AtomP (arrowDialect ds) IdP
fromRProg _ (RProg p) = p

resolveRewritten :: String -> RewriteDialects ds -> RewrittenProgram ds a b -> Program ds a b
resolveRewritten wh ds (RP pre a post) =
    case a'' of
      RId -> AtomP (arrowDialect ds) IdP
      RProg a -> a

  where
    a' = case pre of
           PreId -> a
           _ -> case a of
                  RId -> RProg (preToProgram ds pre)
                  RProg pa -> RProg (AtomP (composeDialect ds) (ComposeP (preToProgram ds pre) pa))

    a'' = case provePostIsId post of
            Nothing -> error ("Impossible: " ++ wh ++ " post: " ++ show post)
            Just Refl -> a'

rewriteM :: forall prog m a b
          . (Monad m, GenericProgram prog)
         => DialectSet (ProgramDialects prog) -> RewriteDialects (ProgramDialects prog)
         -> (forall a b d. prog a b ->
             Located (ProgramDialects prog) d ->
             RewrittenAtom (Program (ProgramDialects prog)) d a b ->
             m (RewrittenAtom (Program (ProgramDialects prog)) d a b))
         -> prog a b -> m (Program (ProgramDialects prog) a b)
rewriteM ds rewriteDialects mkRewrite p =
    resolveRewritten "final" rewriteDialects <$> cataProgramM ds pure mkRewrite' p
  where
    mkRewrite' :: forall a b d. prog a b -> Located (ProgramDialects prog) d -> d (RewrittenProgram (ProgramDialects prog)) (Atom a b) -> m (RewrittenProgram (ProgramDialects prog) a b)
    mkRewrite' p l@(getDialectFromSet ds -> Dict) d
      | Just Refl <- eqT @d @Compose = pure (rewriteCompose ds rewriteDialects d)
      | Just Refl <- eqT @d @StrongP = pure (rewriteStrong rewriteDialects d)
      | Just Refl <- eqT @d @CartesianP = pure (rewriteCartesian ds rewriteDialects d)
      | otherwise = do
          let x = case queryInterface @Rewritable (Proxy @d) of
                    Nothing -> Just (RewrittenAtom PreId (RProg (OneAtom (fmapProgram id (resolveRewritten "inner" rewriteDialects) d))) PostId)
                    Just Dict -> rewriteAtom ds rewriteDialects (asProgram (arrowDialect rewriteDialects)) d
          case x of
            Nothing -> error "Could not rewrite" -- TODO
            Just d' -> do
              x' <- mkRewrite p l d'
              case x' of
                RewrittenAtom pre RId post -> pure (RP pre RId post)
                RewrittenAtom pre (RProg (OneAtom d'')) post -> pure (RP pre (RProg (AtomP l d'')) post)
--                  case queryInterface @Rewritable (Proxy @d) of
--                    Nothing ->
--                        pure (RP pre (RProg (AtomP l (fmapProgram id (resolveRewritten "inner" rewriteDialects) d''))) post)
--                    Just Dict ->
--                        case rewriteAtomxb ds (asProgram (arrowDialect rewriteDialects)) pre d'' post of
--                          Nothing -> error ("Could not rewrite " ++ show (opNameStr ds d))
--                          Just (RewrittenAtom pre d''' post) ->
--                              case d''' of
--                                RId -> pure (RP pre RId post)
--                                RProg (OneAtom d'''') -> pure (RP pre (RProg (AtomP l d'''')) post)

data RewrittenAtom pgm d a b where
    RewrittenAtom :: Pre a b -> RProg (OneAtom pgm d) b c -> Post c e -> RewrittenAtom pgm d a e

data Polymorphic p a b where
    Polymorphic :: p a b -> Post b c -> Polymorphic p a c

class Rewritable d where
    rewriteAtom :: DialectSet ds -> RewriteDialects ds
                -> (forall a b. RProg (Program ds) a b -> Program ds a b)
                -> d (RewrittenProgram ds) (Atom a b)
                -> Maybe (RewrittenAtom (Program ds) d a b)

    polymorphizeAtom :: DialectSet (ProgramDialects pgm) -> (forall x x' y. Pre x x' -> pgm x y -> Maybe (pgm x' y))
                     -> Pre a a' -> d pgm (Atom a c) -> Maybe (RewrittenAtom pgm d a c)

polymorphize :: forall d pgm a a' c
              . Dialect d
             => DialectSet (ProgramDialects pgm) -> (forall x x' y. Pre x x' -> pgm x y -> Maybe (pgm x' y))
             -> Pre a a' -> d pgm (Atom a c)
             -> Maybe (RewrittenAtom pgm d a c)
polymorphize ds decompose pre d
  | Just Refl <- eqT @d @ArrowP, IdP <- d = Just (RewrittenAtom pre RId (invertPre pre))
  | PreId <- pre = Just (RewrittenAtom PreId (RProg (OneAtom d)) PostId)
  | Just Dict <- queryInterface @Rewritable (Proxy @d) = polymorphizeAtom ds decompose pre d
  | Just Refl <- eqT @d @Compose, ComposeP g f <- d = trace ("Polymorphize compose " ++ show pre) $ do
      g' <- decompose pre g
      pure (RewrittenAtom pre (RProg (OneAtom (ComposeP g' f))) PostId)
  | Just Refl <- eqT @d @CartesianP =
      case (pre, d) of
        (PreDropFst PreId, SndP) -> Just (RewrittenAtom (PreDropFst PreId) RId PostId)
        (PreDropSnd PreId, FstP) -> Just (RewrittenAtom (PreDropSnd PreId) RId PostId)
        (PrePair a b, SndP) -> Just (RewrittenAtom (PreDropFst b) RId (invertPre b))
        (PrePair a b, FstP) -> Just (RewrittenAtom (PreDropSnd a) RId (invertPre a))
        (_, BroadcastP) -> Just (RewrittenAtom pre (RProg (OneAtom BroadcastP)) (invertPre (PrePair pre pre)))
        _ -> error ("Fail cartesian " ++ show pre ++ " in " ++ show d)
  | Just Refl <- eqT @d @StrongP, BimapP a b <- d =
      case pre of
        PrePair f g -> do
          a' <- decompose f a
          b' <- decompose g b
          pure (RewrittenAtom pre (RProg (OneAtom (BimapP a' b'))) PostId)
  | otherwise = Nothing

decomposePre :: Pre a a' -> Pre a b -> Maybe (Pre a' b)
decomposePre PreId PreId = Just PreId
decomposePre PreEmpty PreEmpty = Just PreEmpty
decomposePre (PreDropFst f) (PreDropFst g) = decomposePre f g
decomposePre (PreDropSnd f) (PreDropSnd g) = decomposePre f g
decomposePre (PrePair _ f) (PreDropFst g) = PreDropFst <$> decomposePre f g
decomposePre (PrePair f _) (PreDropSnd g) = PreDropSnd <$> decomposePre f g
decomposePre (PrePair f1 g1) (PrePair f2 g2) = PrePair <$> decomposePre f1 f2 <*> decomposePre g1 g2
decomposePre _ _ = Nothing

invertPre :: Pre a b -> Post b a
invertPre PreId = PostId
invertPre (PreDropFst xs) = PostSndOnly (invertPre xs)
invertPre (PreDropSnd xs) = PostFstOnly (invertPre xs)
invertPre (PrePair a b) = PostPair (invertPre a) (invertPre b)
invertPre PreEmpty = PostUnused

composePre :: Pre a b -> Pre b c -> Pre a c
composePre PreId x = x
composePre x PreId = x
composePre _ PreEmpty = PreEmpty
composePre (PreDropFst xs) x = PreDropFst (composePre xs x)
composePre (PreDropSnd xs) x = PreDropSnd (composePre xs x)
composePre (PrePair x y) (PrePair a b) = PrePair (composePre x a) (composePre y b)
composePre (PrePair x _) (PreDropSnd f) = PreDropSnd (composePre x f)
composePre (PrePair _ y) (PreDropFst f) = PreDropFst (composePre y f)

composePost :: Post a b -> Post b c -> Post a c
composePost PostId x = x
composePost x PostId = x
composePost PostUnused _ = PostUnused
composePost (PostFstOnly x) (PostPair a b) = PostFstOnly (composePost x a)
composePost (PostSndOnly x) (PostPair a b) = PostSndOnly (composePost x b)

rewrite :: GenericProgram prog
        => DialectSet (ProgramDialects prog) -> RewriteDialects (ProgramDialects prog)
        -> (forall a b d. prog a b ->
             Located (ProgramDialects prog) d ->
             RewrittenAtom (Program (ProgramDialects prog)) d a b ->
             RewrittenAtom (Program (ProgramDialects prog)) d a b)
        -> prog a b -> Program (ProgramDialects prog) a b
rewrite ds rewriteDialects mkRewrite p =
  runIdentity (rewriteM ds rewriteDialects (\p l d -> pure (mkRewrite p l d)) p)

preToProgram :: RewriteDialects ds -> Pre a b -> Program ds a b
preToProgram ds (PreDropFst andThen) =
    case andThen of
      PreId -> AtomP (cartesianDialect ds) SndP
      _ -> AtomP (composeDialect ds) (ComposeP (AtomP (cartesianDialect ds) SndP) (preToProgram ds andThen))
preToProgram ds (PreDropSnd andThen) =
    case andThen of
      PreId -> AtomP (cartesianDialect ds) FstP
      _ -> AtomP (composeDialect ds) (ComposeP (AtomP (cartesianDialect ds) FstP) (preToProgram ds andThen))
preToProgram ds (PrePair a b) = AtomP (strongDialect ds) (BimapP (preToProgram ds a) (preToProgram ds b))
preToProgram ds PreEmpty = AtomP (cartesianDialect ds) EmptyP
preToProgram ds PreId = AtomP (arrowDialect ds) IdP

preToRProg :: RewriteDialects ds -> Pre a b -> RProg (Program ds) a b
preToRProg _ PreId = RId
preToRProg ds p = RProg (preToProgram ds p)

provePostIsId :: Post a b -> Maybe (a :~: b)
provePostIsId PostFstOnly {} = Nothing
provePostIsId PostSndOnly {} = Nothing
provePostIsId (PostPair a b) = do
  Refl <- provePostIsId a
  Refl <- provePostIsId b
  pure Refl
provePostIsId PostId = Just Refl
provePostIsId PostUnused = Nothing

-- Rewrite

rewrite' :: DialectSet ds -> RewriteDialects ds -> PreRewrite ds a b -> RewrittenProgram ds a b
rewrite' _ _ (PR pre RId post) = RP pre RId post
rewrite' ds rewriteDialects p@(PR pre (RProg (AtomG (l@(getDialectFromSet ds -> Dict) :: Located ds d) d)) post)
  | Just Refl <- matchLocated l (composeDialect rewriteDialects) =
      trace ("Eliminate compose " ++ show (pre, post)) $
      case rewriteCompose ds rewriteDialects (fmapProgram id (rewrite' ds rewriteDialects) d) of
        RP pre' p post' -> trace ("Eliminated " ++ show (pre', post')) (RP (pre `composePre` pre') p (post' `composePost` post))
  | Just Refl <- matchLocated l (strongDialect rewriteDialects) =
      trace "Eliminate strong" $
      case rewriteStrong rewriteDialects (fmapProgram id (rewrite' ds rewriteDialects) d) of
        RP pre' p post' -> RP (pre `composePre` pre') p (post' `composePost` post)
  | Just Refl <- matchLocated l (cartesianDialect rewriteDialects) =
      trace "eliminate cartesian" $
      case rewriteCartesian ds rewriteDialects (fmapProgram id (rewrite' ds rewriteDialects) d) of
        RP pre' p post' -> RP (pre `composePre` pre') p ( post' `composePost` post)
  | Just Refl <- matchLocated l (arrowDialect rewriteDialects), IdP <- d =
      RP pre RId post
  | otherwise =
      let d' = fmapProgram id (rewrite' ds rewriteDialects) d
      in case queryInterface @Rewritable (Proxy @d) of
           Just Dict
             | Just (RewrittenAtom pre' d'' post') <- rewriteAtom ds rewriteDialects (asProgram (arrowDialect rewriteDialects)) d' ->
                case d'' of
                  RId -> RP (pre `composePre` pre') RId (post' `composePost` post)
                  RProg (OneAtom d''') -> RP (pre `composePre` pre') (RProg (AtomP l d''')) (post' `composePost` post)
           _ -> RP pre (RProg (AtomP l (fmapProgram id (resolveRewritten "inner" rewriteDialects) d'))) post



