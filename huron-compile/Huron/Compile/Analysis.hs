module Huron.Compile.Analysis where

import Huron.Compile.Types hiding (Type)

import Control.Monad.Identity (runIdentity)

import Data.Kind (Type)
import Data.Functor.Const (Const)

-- | Programs with analyses
data Analyzed (analyses :: [AnalysisKind]) (ds :: [DialectKind]) a b where
    Analyzed :: AnalysisSet analyses a b -> AtomG (Analyzed analyses ds) a b -> Analyzed analyses ds a b

data AnalysisSet (analyses :: [AnalysisKind]) a b where
    NoAnalyses :: AnalysisSet '[] a b
    AddAnalysis :: analysis a b -> AnalysisSet xs a b -> AnalysisSet (analysis ': xs) a b

type AnalysisKind = Type -> Type -> Type

data DataFlowAnalysis o a b where
    DataFlowAnalysis :: Layout (Const o) a -> Layout (Const o) b -> DataFlowAnalysis o a b

type instance ProgramDialects (Analyzed xs ds) = ds

-- Join lattice

class JoinLattice a where
    bottom :: a
    joinM :: a -> a -> Maybe a
    showJL :: a -> String

newtype Join a = Join { getJoin :: a }

instance JoinLattice a => Semigroup (Join a) where
    Join a <> Join b = case joinM a b of
                         Nothing -> Join a
                         Just c  -> Join c

instance JoinLattice a => Monoid (Join a) where
    mempty = Join bottom

startAnalysis :: DialectSet ds -> Program ds a b -> Analyzed '[] ds a b
startAnalysis ds = cataProgram ds id (\_ d p -> Analyzed NoAnalyses (AtomG d p))

instance GenericProgram (Analyzed as ds) where
    viewAtom (Analyzed _ x) = x
    setAtom x (Analyzed as _) = Analyzed as x

extendAnalysisWithAtomM
  :: Applicative m
  => DialectSet ds -> (forall i o (d :: DialectKind). Dialect d => d (Analyzed (a ': as) ds) (Atom i o) -> a i o -> m (a' i o))
  -> Analyzed (a ': as) ds x y -> m (Analyzed (a' ': a ': as) ds x y)
extendAnalysisWithAtomM ds f (Analyzed (AddAnalysis a as) (AtomG d@(getDialectFromSet ds -> Dict) p)) =
    Analyzed <$> (AddAnalysis <$> f p a <*> pure (AddAnalysis a as))
             <*> (AtomG d <$> opPrograms pure (extendAnalysisWithAtomM ds f) p)

extendAnalysisM :: Applicative m
                => DialectSet ds -> (forall i o. a i o -> m (a' i o))
                -> Analyzed (a ': as) ds x y -> m (Analyzed (a' ': a ': as) ds x y)
extendAnalysisM ds f = extendAnalysisWithAtomM ds (\_ -> f)

extendAnalysisWithAtom :: DialectSet ds -> (forall i o d. Dialect d => d (Analyzed (a ': as) ds) (Atom i o) -> a i o -> a' i o)
                       -> Analyzed (a ': as) ds x y -> Analyzed (a' ': a ': as) ds x y
extendAnalysisWithAtom ds f a = runIdentity (extendAnalysisWithAtomM ds (\d -> pure . f d) a)

extendAnalysis :: DialectSet ds -> (forall i o. a i o -> a' i o)
               -> Analyzed (a ': as) ds x y -> Analyzed (a' ': a ': as) ds x y
extendAnalysis ds f a = runIdentity (extendAnalysisM ds (pure . f) a)

fmapAnalyses :: DialectSet ds -> (forall i o. AnalysisSet as i o -> AnalysisSet as' i o) -> Analyzed as ds i o -> Analyzed as' ds i o
fmapAnalyses ds f (Analyzed as (AtomG d@(getDialectFromSet ds -> Dict) p)) =
    Analyzed (f as) (AtomG d (fmapProgram id (fmapAnalyses ds f) p))

traverseAnalysisWithAtom
  :: Applicative m
  => DialectSet ds -> (forall i o (d :: DialectKind). Dialect d => d (Analyzed (a ': as) ds) (Atom i o) -> a i o -> m (a' i o))
  -> Analyzed (a ': as) ds x y -> m (Analyzed (a' ':as) ds x y)
traverseAnalysisWithAtom ds f (Analyzed (AddAnalysis a as) (AtomG d@(getDialectFromSet ds -> Dict) p)) =
    Analyzed <$> (AddAnalysis <$> f p a <*> pure as)
             <*> (AtomG d <$> opPrograms pure (traverseAnalysisWithAtom ds f) p)

traverseAnalysis :: Applicative m
                 => DialectSet ds -> (forall i o. a i o -> m (a' i o))
                 -> Analyzed (a ': as) ds x y -> m (Analyzed (a' ':as) ds x y)
traverseAnalysis ds f = traverseAnalysisWithAtom ds (\_ -> f)

fmapAnalysisWithAtom :: DialectSet ds -> (forall i o d. Dialect d => d (Analyzed (a ': as) ds) (Atom i o) -> a i o -> a' i o)
                     -> Analyzed (a ': as) ds x y -> Analyzed (a' ': as) ds x y
fmapAnalysisWithAtom ds f a = runIdentity (traverseAnalysisWithAtom ds (\d -> pure . f d) a)

fmapAnalysis :: DialectSet ds -> (forall i o. a i o -> a' i o)
             -> Analyzed (a ': as) ds x y -> Analyzed (a' ': as) ds x y
fmapAnalysis ds f a = runIdentity (traverseAnalysis ds (pure . f) a)

data TypedProgram ds a b where
    TP :: Layout (Typed (Program ds)) a -> Layout (Typed (Program ds)) b -> TypedProgram ds a b

annotateProgTypes :: Layout (Typed (Program ds)) x -> DialectSet ds
                  -> Analyzed as ds x y -> (Analyzed (TypedProgram ds ': as) ds x y, Layout (Typed (Program ds)) y)
annotateProgTypes inputType ds =
    cataProgramWithLayout inputType ds (\OperandInfo { opType = t } -> Typed t)
       (\(Analyzed as _) inputTy l p ->
            let outputTy = programType ds inputTy p'
                p' = Analyzed (AddAnalysis (TP inputTy outputTy) as) (AtomG l p)
            in p')

getTopAnalysis :: Analyzed (a ': as) ds x y -> a x y
getTopAnalysis (Analyzed (AddAnalysis a _) _) = a

analyses :: Analyzed as ds x y -> AnalysisSet as x y
analyses (Analyzed as _) = as

popAnalysis :: AnalysisSet (a ': as) x y -> AnalysisSet as x y
popAnalysis (AddAnalysis _ as) = as

headAnalysis :: AnalysisSet (a ': as) x y -> a x y
headAnalysis (AddAnalysis a _) = a

retractAnalysis :: DialectSet ds -> Analyzed (a ': as) ds x y -> Analyzed as ds x y
retractAnalysis ds = cataProgram ds id (\old d a -> Analyzed (popAnalysis (analyses old)) (AtomG d a))
