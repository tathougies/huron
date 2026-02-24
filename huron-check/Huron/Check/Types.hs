-- | Provides a DSL to describe the formal semantics of dialects
--
-- These descritions can be compiled down to a variety of backends.
--
-- Escape hatches provided to reference data types defined in these
-- backends, so that invariants can be expressed.
--
-- Note Haskell does not do checking. All it does is enforce that the
-- generated data types correspond to coherent instances of the
-- semantics.

module Huron.Check.Types where

import           Huron.Compile.Types

import           Control.Lens (Prism')
import           Control.Monad.Identity (runIdentity)
import           Control.Monad.State (State, state, runState)

import           Data.Functor.Const (Const(..))
import           Data.Functor.Product (Product(..))
import qualified Data.Kind as K (Type)
import           Data.Typeable (Typeable)
import           Data.Void (Void)

--class HasSemantics dialect where
--    type RequiredForSemantics dialect :: [DialectKind]
--    dialectSemantics :: Semantics dialect
--
---- The semantics specifies reduction rules over the dialects
--data Semantics dialect
--    = Semantics [Reduction dialect]
--
---- The right kinded free monad structure over arrows
--data HoleyProgram ds hole a b where
--    HPHole :: hole a b -> HoleyProgram ds a b
--    HPProgram :: AtomG (HoleyProgram ds hole) a b -> HoleyProgram ds holey a b

-- -- | An opmodel describes operations
-- data OpModel dialect where
--     OpModel :: (forall m. OpDeclM dialect m => m ()) -> OpModel dialect
-- 
-- data InDecl s
-- type instance XEmptyL (InDecl s) = 'True
-- type instance XScalarL (InDecl s) = 'True
-- type instance XCombineL (InDecl s) = 'True
-- type instance XL (InDecl s) = InDeclX s
-- 
-- data InDeclX s (f :: K.Type -> K.Type) a where
--     InDeclVar :: VarProof s a -> InDeclX s f a
-- 
-- varLayout :: VarProof s a -> Layout' (InDecl s) f a
-- varLayout v = XL (InDeclVar v)
-- 
-- data OpDecl s (pgm :: K.Type -> K.Type -> K.Type) dialect where
--     OpDecl :: Layout' (InDecl s) (Const ()) a -> dialect pgm (Atom a b) -> OpDecl s pgm dialect
-- 
-- class Monad m => OpDeclM dialect m where
--     op :: VarIntros v -> (forall pgm s. (forall a b. VarProof s a -> VarProof s b -> pgm a b) -> v s -> OpDecl s pgm dialect) -> m ()
-- 
-- data VarIntros a where
--     VIUnit :: VarIntros (Const ())
--     VIPair :: VarIntros a -> VarIntros b -> VarIntros (Product a b)
--     VIVar  :: VarIntros Var
-- 
-- data Var s where
--     V :: VarProof s a -> Var s
-- 
-- data VarProof s a where
--     VarProof :: Int -> VarProof s a
-- 
-- arrowOpModel :: OpModel ArrowP
-- arrowOpModel = OpModel $ do
--                  op VIVar (\_ (V a) -> OpDecl (varLayout a) IdP)
-- 
-- composeOpModel :: OpModel Compose
-- composeOpModel = OpModel $ op (VIPair VIVar (VIPair VIVar VIVar))
--                               (\pgm (Pair (V a) (Pair (V b) (V c)))-> OpDecl (varLayout a) (ComposeP (pgm a b) (pgm b c)))
-- 
-- strongOpModel :: OpModel StrongP
-- strongOpModel = OpModel $ op (VIPair (VIPair VIVar VIVar) (VIPair VIVar VIVar))
--                              (\pgm (Pair (Pair (V a) (V a')) (Pair (V b) (V b'))) -> OpDecl (CombineL (varLayout a) (varLayout b)) (BimapP (pgm a a') (pgm b b')))
-- 
-- cartesianOpModel :: OpModel CartesianP
-- cartesianOpModel = OpModel $ do
--                      op VIVar (\_ (V a) -> OpDecl (varLayout a) BroadcastP)
--                      op (VIPair VIVar VIVar) (\_ (Pair (V a) (V b)) -> OpDecl (CombineL (varLayout a) (varLayout b)) FstP)
--                      op (VIPair VIVar VIVar) (\_ (Pair (V a) (V b)) -> OpDecl (CombineL (varLayout a) (varLayout b)) SndP)
--                      op VIVar (\_ (V a) -> OpDecl (varLayout a) EmptyP)
-- 
-- -- Record of when any op in our op model needs pairs or empty units (i.e., do we include these in our type universe)
-- data OpStructure
--     = OpStructure { needsPairs :: !Bool, needsUnit :: !Bool }
--       deriving Show
-- 
-- instance Semigroup OpStructure where
--     OpStructure aNeedsPair aNeedsUnit <> OpStructure bNeedsPair bNeedsUnit = OpStructure (aNeedsPair || bNeedsPair) (aNeedsUnit || bNeedsUnit)
-- 
-- instance Monoid OpStructure where
--     mempty = OpStructure { needsPairs = False
--                          , needsUnit = False }
-- 
-- newtype OpStructureM a = OpStructureM { runOpStructureM :: State OpStructure a } deriving newtype (Monad, Applicative, Functor)
-- 
-- monomorphizeLayout :: Layout' (InDecl s) (Const ()) a -> Layout (Const ()) a
-- monomorphizeLayout (ScalarL x) = ScalarL x
-- monomorphizeLayout EmptyL = EmptyL
-- monomorphizeLayout (CombineL a b) = CombineL (monomorphizeLayout a) (monomorphizeLayout b)
-- monomorphizeLayout (XL (InDeclVar _)) = error "Do not examine"
-- 
-- instance Dialect dialect => OpDeclM dialect OpStructureM where
--     op = observeOp (\(OpDecl input op) ->
--                         case opDescription knownDialects op of
--                           OpDescription { opCalcOutput = get } ->
--                               let out = snd $
--                                         runIdentity (get undefined -- TODO
--                                                      (monomorpeehizeLayout input) id (\_ -> pure (Const ()))
--                                                      (fmapProgram id (\p -> GetProgramStructure { initialProgram = p
--                                                                                                 , transfer = \p l -> pure (p, _) }) op))
--                               in OpStructureM . state $ \s -> ((), _))
-- 
-- mkVars :: VarIntros a -> a s
-- mkVars = fst . go 0
--   where
--     go :: Int -> VarIntros a -> (a s, Int)
--     go n VIUnit = (Const (), n)
--     go n (VIPair a b) =
--         let (a', n') = go n a
--             (b', n'') = go n' b
--         in (Pair a' b', n'')
--     go n VIVar = (V (VarProof n), n + 1)
-- 
-- data Dummy a b =  Dummy
-- type instance ProgramDialects Dummy = '[]
-- 
-- observeOp :: (OpDecl s Dummy dialect -> m ()) -> VarIntros v -> (forall pgm. (forall a b. VarProof s a -> VarProof s b -> pgm a b) -> v s -> OpDecl s pgm dialect) -> m ()
-- observeOp observe vars mkOp =
--     observe (mkOp (\_ _ -> Dummy) (mkVars vars))
-- 
--  -- Given an op model, determines if this dialect *needs* pairs or units
-- checkOpStructure :: Dialect dialect => OpModel dialect -> OpStructure
-- checkOpStructure (OpModel model) =
--     let (_, needed) = runState (runOpStructureM model) mempty
--     in needed
-- 

-- | A type model for a dialect translates dialect types into backend types
--class TypeModel dialect where
--    typeModel :: TyModelM dialect m => m ()
--
--class TyModelM dialect m where
--    ty :: Typeable ty
--       => dialect pgm (Type ty) -> (ty -> Constructor) -> m ()



--
--
--data Reduction dialect where
--    Reduction :: HoleyProgram (dialect ': RequiredForSemantics dialect) a b
--              -> _
--
--instance HasSemantics ArrowP where
--    type RequiredForSemantics ArrowP = '[]
--
--    semantics = mkSemantics $ do
--                  reduce var (\_ -> IdP) $ \a v k ->
--                    continue k v
--
--instance HasSemantics Compose where
--    type RequiredForSemantics Compose = '[ArrowP]
--
--    semantics = mkSemantics $ do
--                  reduce var (\g -> ComposeP (match IdP) g) $ \g v k -> step g v k
--                  reduce var (\f -> ComposeP f (match IdP)) $ \f v k -> step f v k
--
--instance HasSemantics CartesianP where
--    type RequiredForSemantics CartesianP = '[Compose, ArrowP]
--
--    semantics = mkSemantics $ do
--                  reduce emptyV (\_ -> BroadcastP) $ \_ v k -> returnS (pair v v) k
--                  reduce emptyV (\_ -> FstP) $ \_ v k -> return $


--arithSemantics :: HasDialect Arith ds => Semantics ds
--arithSemantics = semantics $ do
--                   -- Define the value type for IntT
--                   val nat (\n -> ty (IntT . IntType <$> n))

data Semantics ds where
    Semantics :: (forall m. SemanticsM ds m => m ()) -> Semantics ds

semantics :: (forall m. SemanticsM ds m => m ()) -> Semantics ds
semantics = Semantics

data ValParams v where
    VPNat :: ValParams Int -- TODO

class SemanticsM ds m where
    val :: Typeable ty => ValParams v -> Prism' (Types ds ty) v -> m ()

data ValueSemantic ds where
    ValueSemantic :: Typeable ty => ValParams v -> Prism' (Types ds ty) v -> ValueSemantic ds

data ClosedSemantics ds
    = ClosedSemantics
    { closedSemVals :: [ValueSemantic ds]
    }
newtype SemanticsImpl ds a = SemanticsImpl { runSemanticsImpl :: State (ClosedSemantics ds) a } deriving newtype (Monad, Applicative, Functor)

instance SemanticsM ds (SemanticsImpl ds) where
    val params pat = SemanticsImpl . state $ \cs ->
                     ((), cs { closedSemVals = ValueSemantic params pat : closedSemVals cs })


closedSemantics :: Semantics ds -> ClosedSemantics ds
closedSemantics (Semantics a) =
    snd $ runState (runSemanticsImpl a) (ClosedSemantics { closedSemVals = [] })
