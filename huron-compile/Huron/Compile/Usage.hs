module Huron.Compile.Usage where

import           Huron.Compile.Analysis
import           Huron.Compile.Rewrite
import           Huron.Compile.Types hiding (Compose)

import           Control.Monad (join, unless, when)
import           Control.Monad.Identity (runIdentity)
import           Control.Monad.State (State, runState, get, modify, put)

import           Data.Functor.Compose (Compose(..))
import           Data.Functor.Const (Const(..))
import           Data.Functor.Sum (Sum(..))
import qualified Data.Kind as K
import           Data.Monoid (Any(..))
import           Data.Proxy (Proxy(..))
import           Data.Traversable (forM)
import           Data.Typeable (pattern Refl, eqT)
import           Data.Vector (Vector)
import qualified Data.Vector as V
import qualified Debug.Trace as Trace

import           GHC.Stack (HasCallStack, prettyCallStack, callStack)

data Usage
    = Unused
    | Used
      deriving (Show, Eq)

instance JoinLattice Usage where
    bottom = Unused

    showJL Used = "+"
    showJL Unused = "-"

    joinM Unused Unused = Nothing
    joinM Used Used = Nothing
    joinM Unused x = Just x
    joinM x Unused = Just x

type UsageAnalysis = DataFlowAnalysis Usage

data Change a = Change { getChange :: a
                       , changed   :: !Bool } deriving (Functor)

guardChange :: Eq a => a -> a -> Change a
guardChange x1 x2 | x1 == x2 = Change x1 False
                  | otherwise = Change x2 True

fixpoint :: (a -> Change a) -> a -> a
fixpoint f = go
  where
    go a =
        let Change x changed = f a
        in if changed then go x
           else x

instance Applicative Change where
    pure a = Change a False

    Change f df <*> Change x dx = Change (f x) (df || dx)

instance Monad Change where
    Change x dx >>= f =
        case f x of
          Change r df -> Change r (dx || df)

class HasUsageAnalysis (d :: DialectKind) where
    customUsageAnalysis :: d (Analyzed (UsageAnalysis ': as) ds) (Atom i o)
                        -> Layout (Const Usage) i -> Layout (Const Usage) o
                        -> (d (AnnotatedProgram UsageAnalysis (Analyzed (UsageAnalysis ': as) ds)) (Atom i o), Layout (Const Usage) i, Layout (Const Usage) o)

    propagateInputUsages :: d (Analyzed (UsageAnalysis ': as) ds) (Atom i o) -> Bool
    propagateInputUsages _ = False

joinLayout :: forall a o. (HasCallStack, JoinLattice o) => Layout (Const o) a -> Layout (Const o) a -> Change (Layout (Const o) a)
joinLayout = joinLayout'

joinLayout' :: forall a o. JoinLattice o => Layout (Const o) a -> Layout (Const o) a -> Change (Layout (Const o) a)
joinLayout' EmptyL EmptyL = pure EmptyL
joinLayout' (CombineL a b) (CombineL c d) = CombineL <$> joinLayout' a c <*> joinLayout' b d
joinLayout' (ScalarL (Const o)) (ScalarL (Const p)) = ScalarL . Const <$> joinL o p

joinInputTracker :: forall a o. JoinLattice o => InputTracker a o -> InputTracker a o -> Change (InputTracker a o)
joinInputTracker (InputTracker ai ap ar) (InputTracker bi bp br) =
    InputTracker <$> joinLayout ai bi
                 <*> mapM (uncurry joinSomeLayout) (V.zip ap bp)
                 <*> mapM (uncurry joinL) (V.zip ar br)

joinSomeLayout :: forall o. JoinLattice o => SomeLayout (Const o) -> SomeLayout (Const o) -> Change (SomeLayout (Const o))
joinSomeLayout (SomeLayout a) (SomeLayout b) = SomeLayout <$> go a b
  where
    go :: forall a b. Layout (Const o) a -> Layout (Const o) b -> Change (Layout (Const o) a)
    go (ScalarL (Const a)) (ScalarL (Const b)) = ScalarL . Const <$> joinL a b
    go (ScalarL x) _ = pure (ScalarL x)
    go (CombineL a b) (CombineL c d) = CombineL <$> go a c <*> go b d
    go x _ = pure x

joinL :: JoinLattice o => o -> o -> Change o
joinL a b = case joinM a b of
              Nothing -> Change a False
              Just c  -> Change c True

mkLayoutChange :: Eq o => Layout (Const o) a -> Layout (Const o) a -> Change (Layout (Const o) a)
mkLayoutChange a b = traverseLayout (\(Both (Const a) (Const b)) -> Const <$> guardChange a b) (zipLayouts a b)

usageFromInputSig :: InputLayout f a -> Layout g a -> Layout (Const Usage) a
usageFromInputSig (XL AnyL) i = fmapLayout (\_ -> Const Unused) i
usageFromInputSig (ScalarL {}) _ = ScalarL (Const Used)
usageFromInputSig (CombineL a b) (CombineL x y) = CombineL (usageFromInputSig a x) (usageFromInputSig b y)
usageFromInputSig EmptyL _ = EmptyL

class HasPurity p where
    isImpure :: p pgm (Atom a b) -> Bool

checkImpure :: forall d p a b. (Dialect d, GenericProgram p) => DialectSet (ProgramDialects p) -> d p (Atom a b) -> Bool
checkImpure ds p =
  case queryInterface @HasPurity (Proxy @d) of
    Nothing -> getAny (foldProgram (\(viewAtom -> AtomG (getDialectFromSet ds -> Dict) d) -> Any (checkImpure ds d)) p)
    Just Dict -> isImpure p

isNeeded :: forall d p (a :: K.Type) b. (Dialect d, GenericProgram p) => DialectSet (ProgramDialects p) -> d p (Atom a b) -> Layout (Const Usage) b -> Bool
isNeeded ds p o
  | checkImpure ds p = True
  | otherwise = case getJoin (foldLayout (\(Const o) -> Join o) o) of
                  Used -> True
                  Unused -> False

atomUsageAnalysis :: forall a b ds d xs
                   . DialectSet ds -> Located ds d -> d (Analyzed (UsageAnalysis ': xs) ds) (Atom a b)
                  -> Layout (Const Usage) a -> Layout (Const Usage) b
                  -> Change (d (Analyzed (UsageAnalysis ': xs) ds) (Atom a b), Layout (Const Usage) a, Layout (Const Usage) b)
atomUsageAnalysis ds (getDialectFromSet ds -> Dict) p i o =
  let usageAnalysisIface = queryInterface @HasUsageAnalysis (Proxy @d)
      (p', i', o') =
        case usageAnalysisIface of
          Just Dict -> let (p', i', o') = customUsageAnalysis p i o
                       in (Just p', i', o')

          Nothing
            -- Unrealized casts always consume the entire input
            | Just Refl <- eqT @d @BuiltinP, UnrealizedConversionCast into <- p -> (Nothing, fmapLayout (\_ -> Const Used) i, o)
            | otherwise ->
                case opDescription ds p of
                  OpDescription { opInputs = inputs } -> (Nothing, usageFromInputSig inputs i, o)

      iChange = if isNeeded ds p o
                then getChange (joinLayout i i')
                else i

      detectChange :: forall a b. AnnotatedProgram UsageAnalysis (Analyzed (UsageAnalysis ': xs) ds) a b -> Change (Analyzed (UsageAnalysis ': xs) ds a b)
      detectChange (AnnotateProgram (DataFlowAnalysis newInput newOutput)
                                     (Analyzed (AddAnalysis (DataFlowAnalysis oldInput oldOutput) as) pgm)) =
        (\input' output' -> Analyzed (AddAnalysis (DataFlowAnalysis input' output') as) pgm) <$> joinLayout oldInput newInput <*> joinLayout oldOutput newOutput

  in (,,) <$> case p' of { Nothing -> pure p; Just p' -> opPrograms pure detectChange p' } <*> joinLayout iChange i <*> joinLayout o o'

usageAnalysis :: forall ds xs a b. DialectSet ds -> Layout (Typed (Program ds)) a -> Analyzed xs ds a b -> Analyzed (UsageAnalysis ': xs) ds a b
usageAnalysis ds input p = p'
  where
    p' ::  Analyzed (UsageAnalysis ': xs) ds a b
    (p', _, _) = analyzeDataFlowBackward @Usage ds (atomUsageAnalysis ds) (fmapLayout (\_ -> Const Unused) input) (fmapLayout (\_ -> Const Used) resTy) p

    resTy = programType ds input p

markUsage :: Analyzed (ConstProgram ds Usage ': UsageAnalysis ': as) ds a b -> String
markUsage (Analyzed (AddAnalysis (ConstProgram u) (AddAnalysis (DataFlowAnalysis i o) _)) _) =
    let x = case u of { Used -> "[used]"; Unused -> "[unused]" }
    in "[" ++ showLayout (\(Const u) -> show u) i ++ " -> " ++ showLayout (\(Const u) -> show u) o ++ "]"

--data EliminateInputs d p i o where
--    EliminateInputs :: Pre a b -> d p (Atom b c) EliminateInputs d p a c
--
--eliminateInputs :: Dialect d => DialectSet (ProgramDialects p)
--                -> Layout (Const Usage) a -> d p (Atom i o) -> EliminateInputs a
--eliminateInputs ds l d =
--  case opDescription ds d of
--    OpDescription { opInputs = input } ->

data Broadcasted a where
    Broadcasted :: Pre a b -> Post b a -> Post b a -> Broadcasted a

eliminateBimapUnused :: Layout (Const Usage) a -> Layout (Const Usage) a -> Layout (Const Usage) a -> Broadcasted a
eliminateBimapUnused EmptyL EmptyL EmptyL = Broadcasted PreEmpty PostId PostId
eliminateBimapUnused _ (ScalarL (Const u1)) (ScalarL (Const u2)) =
  case (u1, u2) of
    (Unused, Unused) -> Broadcasted PreEmpty PostUnused PostUnused
    (Unused, Used)   -> Broadcasted PreId PostUnused PostId
    (Used, Unused)   -> Broadcasted PreId PostId PostUnused
    (Used, Used)     -> Broadcasted PreId PostId PostId
eliminateBimapUnused (CombineL i1 i2) (CombineL a1 a2) (CombineL b1 b2) =
  case (eliminateBimapUnused i1 a1 b1, eliminateBimapUnused i2 a2 b2) of
    (Broadcasted pre1 c1 d1, Broadcasted pre2 c2 d2) ->
        Broadcasted (prePair pre1 pre2) (postPair c1 c2) (postPair d1 d2)

eliminateUnused' :: forall a b ds. DialectSet ds -> RewriteDialects ds -> Layout (Typed (Program ds)) a -> Program ds a b -> Program ds a b
eliminateUnused' ds rewriteDialects input p =
  let p' = {-# SCC  eliminateUnusedp' #-} usageAnalysis ds input (startAnalysis ds p)

      p'' :: Analyzed '[ConstProgram ds Usage, UsageAnalysis] ds a b
      p'' = extendAnalysisWithAtom ds (\d (DataFlowAnalysis _ o) -> ConstProgram (if isNeeded ds d o then Used else Unused)) p'

      p''' :: PreRewrite ds a b
      p''' = cataProgram ds id (\(Analyzed (AddAnalysis (ConstProgram u) (AddAnalysis (DataFlowAnalysis a b) _)) _) l d ->
                                    case u of
                                      _ | Just Refl <- matchLocated l (cartesianDialect rewriteDialects), BroadcastP <- d ->
                                            case b of
                                              CombineL b1 b2 ->
                                                case eliminateBimapUnused a b1 b2 of
                                                  Broadcasted pre post1 PostUnused -> PR pre RId (PostFstOnly post1)
                                                  Broadcasted pre PostUnused post2 -> PR pre RId (PostSndOnly post2)
                                                  Broadcasted pre PostUnused PostUnused -> PR PreEmpty RId PostUnused
                                                  Broadcasted pre post1 post2-> PR pre (RProg (AtomG l BroadcastP)) (postPair post1 post2)

                                      Used | Dict <- getDialectFromSet ds l  ->
                                          case opDescription ds d of
                                            OpDescription { opInputs = inputs } | SomePre usagePre <- generateNewInput inputs a ->
                                              case polymorphize ds (decomposePreRewrite ds) usagePre d of
                                                Nothing -> trace ("Mark used " ++ dumpProgram ds p) $ PR PreId (RProg (AtomG l d)) PostId
                                                Just (RewrittenAtom pre RId post) -> trace ("Mark used id " ++ show pre ++ " " ++ show post ++ " show with output usage " ++ showLayout (\(Const u) -> show u) b) $ PR pre RId post
                                                Just (RewrittenAtom pre (RProg (OneAtom d')) post) -> PR pre (RProg (AtomG l d')) post
                                      Unused -> trace ("Mark unused " ++ dumpProgram ds p) $ PR PreEmpty RId PostUnused) p''

      p'''' = resolveRewritten "eliminateUnused'" rewriteDialects $
              rewrite' ds rewriteDialects ({-# SCC eliminateUnusedp''' #-} p''')

--                                           RP pre (RProg (AtomP l p)) post ->
--                               case c of
--                                 Unused -> trace ("Mark unused " ++ dumpProgram' ds markUsage x) $
--                                           RP PreEmpty RId PostUnused
--                                 Used   -> trace ("Mark used " ++ dumpProgram' ds markUsage x ++ " input=" ++ showUsage i) $
--                                           RP PreId (RProg (AtomP l p)) PostId) p''

  in p''''

decomposePreRewrite :: DialectSet ds -> Pre x x' -> PreRewrite ds x y -> Maybe (PreRewrite ds x' y)
decomposePreRewrite ds pre (PR pre' f g) = trace ("decompose prerewrite " ++ show pre ++ " |  " ++ show pre' ++ " = " ++ show (decomposePre pre pre')) (PR <$> decomposePre pre pre' <*> pure f <*> pure g)

propagateUsage :: Pre a b -> Layout (Const Usage) a -> Layout (Const Usage) b
propagateUsage (PreDropFst b) (CombineL _ y) = propagateUsage b y
propagateUsage (PreDropSnd a) (CombineL x y) = propagateUsage a x
propagateUsage (PrePair a b) (CombineL x y) = CombineL (propagateUsage a x) (propagateUsage b y)
propagateUsage PreEmpty l = EmptyL
propagateUsage PreId l = l

data SomePre a where
    SomePre :: Pre a a' -> SomePre a

generateNewInputPoly :: Layout (Const Usage) a -> SomePre a
generateNewInputPoly u
    | Unused <- getJoin (foldLayout (\(Const x) -> Join x) u) = SomePre PreEmpty
generateNewInputPoly (ScalarL _) = SomePre PreId
generateNewInputPoly EmptyL = SomePre PreEmpty
generateNewInputPoly (CombineL a b) =
    case (generateNewInputPoly a, generateNewInputPoly b) of
--      (SomePre PreEmpty, SomePre PreEmpty) -> SomePre PreEmpty
--      (SomePre PreEmpty, SomePre bpre) -> SomePre (PreDropFst bpre)
--      (SomePre apre, SomePre PreEmpty) -> SomePre (PreDropSnd apre)
      (SomePre apre, SomePre bpre) ->
          SomePre (PrePair apre bpre)

generateNewInput :: InputLayout f a -> Layout (Const Usage) a -> SomePre a
generateNewInput (XL AnyL) u = generateNewInputPoly u
generateNewInput (CombineL a b) (CombineL au bu) =
    case (generateNewInput a au, generateNewInput b bu) of
      (SomePre apre, SomePre bpre) -> SomePre (PrePair apre bpre)
generateNewInput (ScalarL _) x = SomePre PreId -- TODO should check if this can be eliminated if usag is Unused
generateNewInput EmptyL _ = SomePre PreEmpty

data ValueSrc input ds a where
    FromInput :: DatumLoc input a -> ValueSrc input ds a
    FromResult :: Int -> ValueSrc input ds (Value a)
    FromProgram :: Int -> DatumLoc x a -> ValueSrc input ds a

data InputTracker a o where
    InputTracker :: Layout (Const o) a
                 -> Vector (SomeLayout (Const o))
                 -> Vector o
                 -> InputTracker a o

type DFTracker a o = State (Int, Int, InputTracker a o)
type DFValue a o ds =  Both (Const o) (ValueSrc a ds)

analyzeDataFlow :: forall o ds xs a b
                 . JoinLattice o
                => DialectSet ds
                -> (forall d a b. Located ds d -> d (Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds) (Atom a b) ->
                                  Layout (Const o) a -> Layout (Const o) b -> Change (d (Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds) (Atom a b), Layout (Const o) a, Layout (Const o) b))
                -> Layout (Const o) a -> Layout (Const o) b -> Analyzed xs ds a b
                -> (Analyzed (DataFlowAnalysis o ': xs) ds a b, Layout (Const o) a, Layout (Const o) b)
analyzeDataFlow ds f i o p =
    let (p', i', o') = analyzeDataFlow' ds f id id i o (assignBottoms ds i p)
    in (fmapAnalyses ds (\(AddAnalysis df (AddAnalysis _ a)) -> AddAnalysis df a) p', i', o')

analyzeDataFlowBackward :: forall o ds xs a b
                         . JoinLattice o
                        => DialectSet ds
                        -> (forall d a b. Located ds d -> d (Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds) (Atom a b) ->
                                          Layout (Const o) a -> Layout (Const o) b -> Change (d (Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds) (Atom a b), Layout (Const o) a, Layout (Const o) b))
                        -> Layout (Const o) a -> Layout (Const o) b -> Analyzed xs ds a b
                        -> (Analyzed (DataFlowAnalysis o ': xs) ds a b, Layout (Const o) a, Layout (Const o) b)
analyzeDataFlowBackward ds f i o p =
    let (p', i', o') = analyzeDataFlow' ds f (fmapLayout (\_ -> Const bottom)) id i o (assignBottoms ds i p)
    in (fmapAnalyses ds (\(AddAnalysis df (AddAnalysis _ a)) -> AddAnalysis df a) p', i', o')

buildInitialTracker :: forall a o ds xs b. JoinLattice o => DialectSet ds -> Layout (Const o) a -> Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds a b -> InputTracker a o
buildInitialTracker ds i (Analyzed _ (AtomG d@(getDialectFromSet ds -> Dict) p)) = t
    where
      (_, t) = runState go (InputTracker i mempty mempty)

      addResult :: forall x. ResultInfo ds x -> State (InputTracker a o) ()
      addResult OperandInfo {} = do
        InputTracker i ps rs <- get
        put (InputTracker i ps (V.snoc rs bottom))

      addProgram :: forall x. Layout (Const o) x -> State (InputTracker a o) ()
      addProgram l = do
        InputTracker i ps rs <- get
        put (InputTracker i (V.snoc ps (SomeLayout l)) rs)

      go =
          case opDescription ds p of
            OpDescription { opCalcOutput = get } ->
                get d i id (\r@OperandInfo {} -> addResult r >> pure (Const bottom)) $
                fmapProgram id (\p -> GetProgramStructure { initialProgram = p
                                                          , transfer = \p' l ->
                                                                       let skel = programOutputSkeleton ds l (\OperandInfo {} -> Const bottom) p'
                                                                       in addProgram skel >> pure (p', skel)}) p

data InputMap a b = InputMap (Layout (DatumLoc a) a) (Layout (DatumLoc b) b)

analyzeDataFlow' :: forall o ds xs a b
                  . JoinLattice o
                 => DialectSet ds
                 -> (forall d a b. Located ds d -> d (Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds) (Atom a b) ->
                                   Layout (Const o) a -> Layout (Const o) b -> Change (d (Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds) (Atom a b), Layout (Const o) a, Layout (Const o) b))
                 -> (forall a. Layout (Const o) a -> Layout (Const o) a) -> (forall a. Layout (Const o) a -> Layout (Const o) a)
                 -> Layout (Const o) a -> Layout (Const o) b -> Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds a b
                 -> (Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds a b, Layout (Const o) a, Layout (Const o) b)
analyzeDataFlow' ds f transferIn transferOut i o p =
    (finalP, finalI, finalO)
  where
    (finalP, _, finalI, finalO) =
        let final@(p',_,i',o') = fixpoint iterate (p, buildInitialTracker ds i p, i, o)
            nm :: OpName
            nm = case p' of
                   Analyzed _ (AtomG (getDialectFromSet ds -> Dict) p'') -> opNameStr ds p''
            DataFlowAnalysis i'' o'' = getTopAnalysis p'
        in final

    iterate :: (Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds a b, InputTracker a o, Layout (Const o) a, Layout (Const o) b) -> Change (Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds a b, InputTracker a o, Layout (Const o) a, Layout (Const o) b)
    iterate (p, t, i, o) = {-# SCC "analyzeDataFlow/iterate" #-} do
      (p', t', i', o') <- analyze p t i o
      i'' <- joinLayout i' i
      o'' <- joinLayout o' o
      pure (p', t', i'', o'')

    analyze :: Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds a b -> InputTracker a o -> Layout (Const o) a -> Layout (Const o) b
            -> Change (Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds a b, InputTracker a o, Layout (Const o) a, Layout (Const o) b)
    analyze p@(Analyzed (AddAnalysis (DataFlowAnalysis curIn curOut) as@(AddAnalysis inputLocs@(InputMap inputLocs' _) _)) pgm@(AtomG (d@(getDialectFromSet ds -> Dict) :: Located ds d) x)) t@(InputTracker _ ps rs) i o = do
      nextOut <- joinLayout (getChange (joinLayout o curOut)) curOut
      nextIn  <- joinLayout (getChange (joinLayout i curIn)) curIn

      (x', nextIn', nextOut') <- f d x nextIn nextOut
      case opDescription ds x' of
          OpDescription { opCalcOutput = calcOutput } -> do
            let inputMap = zipLayouts i (fmapLayout FromInput inputLocs')

                mkResult :: forall x. ResultInfo ds x -> DFTracker a o (DFValue a o ds x)
                mkResult i@OperandInfo {} = do
                  (r, p, t) <- get
                  put (r + 1, p, t)
                  pure (Both (Const (rs `V.unsafeIndex` r)) (FromResult r))

                joinInput :: DatumLoc a x -> o -> DFTracker a o ()
                joinInput loc o = {-# SCC joinInput #-} do
                  (r, p, InputTracker t ps rs) <- get
                  put (r, p, InputTracker (runIdentity (datum loc (\(Const c) -> pure $ Const (getChange (joinL c o))) t)) ps rs)

                joinResult :: Int -> o -> DFTracker a o ()
                joinResult i o = {-# SCC joinResult #-} do
                  (r, p, InputTracker t ps rs) <- get
                  let o' = getChange (joinL (rs `V.unsafeIndex` i) o)
                  put (r, p, InputTracker t ps (rs V.// [(i, o')]))

                joinProgram :: Int -> DatumLoc someOut x -> o -> DFTracker a o ()
                joinProgram i l o = {-# SCC joinProgram #-} do
                  (r, p, InputTracker t ps rs) <- get
                  let p' = case ps `V.unsafeIndex` i of
                             SomeLayout pLay -> SomeLayout (modifyAtLocPartial pLay l (\(Const old) -> Const $ getChange (joinL old o)))
                      ps' = ps V.// [(i, p')]
                  put (r, p, InputTracker t ps' rs)


                backpermute :: forall x. Layout (ValueSrc a ds) x -> Layout (Const o) x -> DFTracker a o ()
                backpermute inputSrcs oldInput =
                    {-# SCC backpermute #-}
                    traverseLayout_ (\(Both (Const old) src) ->
                                     -- Place 'old' at 'src', which could be the input (InL ..) or (InR ...)
                                     case src of
                                       FromInput inputLoc -> joinInput inputLoc old
                                       FromResult i -> joinResult i old
                                       FromProgram pi loc -> joinProgram pi loc old
                                    ) (zipLayouts oldInput inputSrcs)

                lookupOutput :: forall g x. Int -> Layout g x -> Layout (Const o) x
                lookupOutput i model =
                    case ps V.! i of
                      SomeLayout p' ->
                        case matchLayoutsPartial (\(Const x) -> Const x) model p' of
                          Nothing -> error "Bad reference"
                          Just p'' -> p''

                xRecurse :: d (GetProgramStructure' (Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds) (DFTracker a o) (DFValue a o ds)) (Atom a b)
                xRecurse = fmapProgram id (\pgm -> GetProgramStructure { initialProgram = pgm
                                                                       , transfer = \pgm' input -> do
                                                                                      (r, p, t) <- get
                                                                                      let programNumber = p
                                                                                      put (r, p + 1, t)

                                                                                      -- The input contains the source of each datum, whether it be from our own inputs, or the output of a program.
                                                                                      -- These locations need to be 'joined' with the input noted for pgm'. This propagates changes up

                                                                                      let DataFlowAnalysis oldInput oldOutput = getTopAnalysis pgm'
                                                                                          InputMap _ outputLocs' = headAnalysis (popAnalysis (analyses pgm'))
                                                                                          inInput = transferIn (fmapLayout fst1 input)
                                                                                          inOutput = transferOut out

                                                                                      -- Lookup the output for program p
                                                                                          out = lookupOutput programNumber (programOutputSkeleton ds (fmapLayout (\_ -> Const ()) input) (\_ -> Const ()) pgm')

                                                                                          nextInput = getChange (joinLayout oldInput inInput)
                                                                                          nextOutput = getChange (joinLayout oldOutput inOutput)

                                                                                          needsRerun = changed (joinLayout nextInput oldInput) || changed (joinLayout nextOutput oldOutput)

                                                                                          (pgm'', input', output') = analyzeDataFlow' ds f transferIn transferOut nextInput nextOutput pgm'

                                                                                          output'' = fmapLayout (\(Both loc o) -> Both o (FromProgram p loc))
                                                                                                       (zipLayouts outputLocs' output')

--                                                                                      when needsRerun (Trace.traceM ("Next input: " ++ showUsage nextInput ++ " old input: " ++ showUsage oldInput ++ "   next output: " ++ showUsage nextOutput ++ "  old output: " ++ showUsage oldOutput))

                                                                                      backpermute (fmapLayout snd1 input) input'

                                                                                      pure (pgm'', output'')
                                                                       }) x'

                ((x'', outputUsages), (_, _, t')) =
                    flip runState (0, 0, InputTracker nextIn' ps rs) $ do
                      (x'', calced) <- calcOutput d inputMap id mkResult xRecurse
                      backpermute (fmapLayout snd1 calced) nextOut'
                      pure (x'', fmapLayout fst1 calced)

            let nextOut'' = getChange (joinLayout outputUsages nextOut')
            t''@(InputTracker nextIn'' _ _) <- joinInputTracker t t'
            pure (Analyzed (AddAnalysis (DataFlowAnalysis nextIn'' nextOut'') as) (AtomG d x''), t'', nextIn'', nextOut'')

assignBottoms :: JoinLattice o => DialectSet ds -> Layout (Const o) a -> Analyzed xs ds a b -> Analyzed (DataFlowAnalysis o ': InputMap ': xs) ds a b
assignBottoms ds i a@(Analyzed as (AtomG d@(getDialectFromSet ds -> Dict) x)) =
  case opDescription ds x of
    OpDescription { opCalcOutput = getOutput } ->
      let (p', o') = runIdentity $
                   getOutput d i id (\_ -> pure (Const bottom))
                     (fmapProgram id (\p -> GetProgramStructure { initialProgram = p
                                                                , transfer = \p l ->
                                                                             case assignBottoms ds l p of
                                                                               p'@(Analyzed (AddAnalysis (DataFlowAnalysis _ o) _) _) -> pure (p', o)}) x)
      in Analyzed (AddAnalysis (DataFlowAnalysis i o') (AddAnalysis (InputMap (mkInputMap i) (mkInputMap o')) as)) (AtomG d p')
--      let o = propagateInput ds (fmapLayout (\_ -> Const ()) i) a
--          i' = fmapLayout (\_ -> Const bottom) i
--          o' = fmapLayout (\_ -> Const bottom) o
--
--      in Analyzed (AddAnalysis (DataFlowAnalysis i' o') as) (AtomG d (fmapProgram id _ x))

showValueSrc :: ValueSrc input ds a -> String
showValueSrc (FromInput i) = "[input " ++ show i ++ "]"
showValueSrc (FromResult i) = "[result " ++ show i ++ "]"
showValueSrc (FromProgram i l) = "[program " ++ show i ++ " " ++ show l ++ "]"

---- | Given a program and an input layout skeleton, find the points in the output layout that preserve the input.
--getInputMap :: forall pgm a b f
--             . GenericProgram pgm => DialectSet (ProgramDialects pgm) -> Layout f a
--            -> pgm a b -> Layout (Compose [] (DatumLoc b)) a
--getInputMap ds input pgm =
--  let inputMap = fmapLayout (Compose . Just) (mkInputMap input)
--      propagateInputs :: forall x y. Layout (Compose Maybe (DatumLoc x)) x -> pgm x y -> Layout (Compose Maybe (DatumLoc x)) y
--      propagateInputs inputMap (viewAtom -> AtomG d@(getDialectFromSet ds -> Dict) x) =
--        case opDescription ds x of
--          OpDescription { opCalcOutput = calcOutput } ->
--            let (_, l) = runIdentity (calcOutput d inputMap id (\_ -> pure (Compose Nothing)) $
--                                      fmapProgram id
--                                        (\pgm -> GetProgramStructure { initialProgram = pgm
--                                                                     , transfer = \pgm inLay ->
--                                                                                  let inputMap' = fmapLayout (Compose . Just) (mkInputMap inLay)
--                                                                                      l' = propagateInputs inputMap' pgm
--                                                                                  in pure (pgm, fmapLayout (\(Compose x) -> Compose . join . fmap getCompose $ fmap (flip getDatum inLay) x) l') })
--                                        x)
--            in l
--
--      output' = propagateInputs inputMap pgm
--      res = fmapLayout (\_ -> Compose []) input
--
--      outputMap' = mkInputMap output'
--
--      (_, res') = runState (traverseLayout_ (\(Both bLoc (Compose maLoc)) ->
--                                                case maLoc of
--                                                  Nothing -> pure ()
--                                                  Just aLoc -> do
--                                                    modify $ \res -> modifyAtDatum aLoc res $ \(Compose xs) -> Compose (bLoc:xs)
--                                           ) (zipLayouts outputMap' output')
--                           ) res
--  in res'
--         let
--                       (_, output') = runIdentity (calcOutput d inputMap (\_ -> pure (Compose Nothing)) (fmapProgram id (\pgm -> GetProgramStructure { initialProgram = pgm
--                                                                                                                                           , transfer = \pgm inLay -> do
--                                                                                                                                                          let l = getInputMap ds input pgm
--                                                                                                                                                          pure (pgm, _) }) x))
--         in res'

showUsage :: JoinLattice o => Layout (Const o) x -> String
showUsage l = "[" ++ foldLayout (\(Const u) -> showJL u) l ++ "]"

matchLayoutsPartial :: (forall a b. g a -> g b) -> Layout f example -> Layout g x -> Maybe (Layout g example)
matchLayoutsPartial _ EmptyL EmptyL = Just EmptyL
matchLayoutsPartial f (ScalarL _) (ScalarL g) = Just (ScalarL (f g))
matchLayoutsPartial f (CombineL a b) (CombineL c d) = CombineL <$> matchLayoutsPartial f a c <*> matchLayoutsPartial f b d
matchLayoutsPartial _ _ _ = Nothing

modifyAtLocPartial :: Layout f a -> DatumLoc a' x -> (forall x. f x -> f x) -> Layout f a
modifyAtLocPartial (ScalarL x) DatumHere f = ScalarL (f x)
modifyAtLocPartial (CombineL a b) (DatumFst xs) f = CombineL (modifyAtLocPartial a xs f) b
modifyAtLocPartial (CombineL a b) (DatumSnd xs) f = CombineL a (modifyAtLocPartial b xs f)
modifyAtLocPartial x _ _ = x
