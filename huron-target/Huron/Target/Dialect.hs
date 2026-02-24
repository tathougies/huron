module Huron.Target.Dialect where

import           Huron.Compile.Types

import           Data.Functor.Const (Const(..))
import qualified Data.Kind as K
import           Data.Monoid (Any(..))
import           Data.String (IsString)
import           Data.Text (Text)
import           Data.Typeable ((:~:)(..), eqT)

data ArchProgram pgm a b where
    ArchComplete :: Layout (DatumLoc i) a ->ArchProgram pgm i a

    ArchInstrs   :: ArchInstrs pgm a b
                 -> ArchProgram pgm b c -- Natural composition
                 -> ArchProgram pgm a c

data ArchInstrs pgm a b where
    ArchInstrPar    :: ArchInstrs pgm a x -> ArchInstrs pgm a y -> ArchInstrs pgm a (x, y)
    ArchInstrSingle :: Layout (DatumLoc a) i -> pgm i o -> Affine o b -> ArchInstrs pgm a b

data Affine a b where
    AId :: Affine a a

    ADropFst :: Affine a c -> Affine (a, b) c
    ADropSnd :: Affine b c -> Affine (a, b) c

    AAssocL :: Affine ((a, b), c) d -> Affine (a, (b, c)) d
    AAssocR :: Affine (a, (b, c)) d -> Affine ((a, b), c) d

    ABimap :: Affine a c -> Affine b d -> Affine (c, d) r -> Affine (a, b) r

data LowerError p where
    CouldNotLower :: p a b -> String -> LowerError p

archProgramLayout :: ArchProgram pgm a b -> Layout (Const ()) b
archProgramLayout (ArchComplete l) = fmapLayout (\_ -> Const ()) l
archProgramLayout (ArchInstrs _ p) = archProgramLayout p

bimapArchPrograms :: ArchProgram p i a -> ArchProgram p i b -> ArchProgram p i (a, b)
bimapArchPrograms (ArchComplete a) (ArchComplete b) = ArchComplete (CombineL a b)
bimapArchPrograms (ArchInstrs a ta) (ArchInstrs b tb) =
    ArchInstrs (ArchInstrPar a b) (bimapArchPrograms (fstProgram ta) (sndProgram tb))

sndProgram :: forall pgm a b c. ArchProgram pgm a b -> ArchProgram pgm (c, a) b
sndProgram (ArchComplete i) = ArchComplete (fmapLayout DatumSnd i)
sndProgram (ArchInstrs is p) = ArchInstrs (go is) p
  where
    go :: forall b'. ArchInstrs pgm a b' -> ArchInstrs pgm (c, a) b'
    go (ArchInstrPar a b) = ArchInstrPar (go a) (go b)
    go (ArchInstrSingle l p o) = ArchInstrSingle (fmapLayout DatumSnd l) p o

fstProgram :: forall pgm a b c. ArchProgram pgm a b -> ArchProgram pgm (a, c) b
fstProgram (ArchComplete i) = ArchComplete (fmapLayout DatumFst i)
fstProgram (ArchInstrs is p) = ArchInstrs (go is) p
  where
    go :: forall b'. ArchInstrs pgm a b' -> ArchInstrs pgm (a, c) b'
    go (ArchInstrPar a b) = ArchInstrPar (go a) (go b)
    go (ArchInstrSingle l p o) = ArchInstrSingle (fmapLayout DatumFst l) p o

composeArchPrograms :: ArchProgram pgm a b -> ArchProgram pgm b c -> ArchProgram pgm a c
composeArchPrograms (ArchComplete i) p = contramapArchProgram i p
composeArchPrograms (ArchInstrs is g) f = ArchInstrs is (composeArchPrograms g f)

contramapArchProgram :: forall pgm a b c. Layout (DatumLoc a) b -> ArchProgram pgm b c -> ArchProgram pgm a c
contramapArchProgram l (ArchComplete l') = ArchComplete (fmapLayout (\loc -> getDatum loc l) l')
contramapArchProgram l (ArchInstrs is p) = ArchInstrs (go is) p
  where
    go :: forall c'. ArchInstrs pgm b c' -> ArchInstrs pgm a c'
    go (ArchInstrSingle l' p o) = ArchInstrSingle (fmapLayout (\loc -> getDatum loc l) l') p o
    go (ArchInstrPar a b) = ArchInstrPar (go a) (go b)

-- | Convert a 'normal' program into an ArchProgram
lowerToArch :: forall p a b f. GenericProgram p => DialectSet (ProgramDialects p) -> Layout f a -> p a b -> Either (LowerError p) (ArchProgram p a b)
lowerToArch ds l p = lowerToArch' (mkInputMap l) p
  where
    lowerToArch' :: forall i a' b'. Layout (DatumLoc i) a' -> p a' b' -> Either (LowerError p) (ArchProgram p i b')
    lowerToArch' input p'@(viewAtom -> AtomG l@(getDialectFromSet ds -> Dict @(Dialect d)) p)
      | Just Refl <- eqT @d @ArrowP, IdP <- p = Right (ArchComplete input)
      | Just Refl <- eqT @d @Compose, ComposeP g f <- p = do
          g' <- lowerToArch' input g
          f' <- lowerToArch' (mkInputMap (archProgramLayout g')) f
          pure (composeArchPrograms g' f')
      | Just Refl <- eqT @d @StrongP, BimapP a b <- p = do
          case input of
            CombineL aInput bInput -> do
              a' <- lowerToArch' aInput a
              b' <- lowerToArch' bInput b
              pure (bimapArchPrograms a' b')
      | Just Refl <- eqT @d @CartesianP =
          case p of
            FstP -> case input of
                      CombineL a _ -> pure (ArchComplete a)
            SndP -> case input of
                      CombineL _ b -> pure (ArchComplete b)
            BroadcastP -> pure (ArchComplete (CombineL input input))
            EmptyP     -> Left (CouldNotLower p' "Cannot eliminate empty")
      | getAny (foldProgram (\_ -> Any True) p) = Left (CouldNotLower p' "contains sub programs")
      | otherwise =
          let out = programOutputSkeleton ds (fmapLayout (\_ -> Const ()) input) (\_ -> Const ()) p'
          in pure (ArchInstrs (ArchInstrSingle input p' AId) (ArchComplete (mkInputMap out)))

-- -- | Fully lowered instruction into target architecture, with register assignments and sequenced instructions
-- data Target arch pgm x where
--     ArchSequence :: ArchProgram arch pgm -> ArchProgram arch pgm -> Target arch pgm (Atom (Value (ArchRegs arch)) (Value (ArchRegs arch)))
--     ArchInstruction :: ArchInstruction arch a b
--                     -> Layout (ArchRegSel arch) a
--                     -> Layout (ArchRegSel arch) b
--                     -> Target arch (Atom (Value (ArchRegs arch)) (Value (ArchRegs arch)))
-- 
--     ArchRegsT :: ArchProgam arch pgm (Type (ArchRegs arch))
-- 
-- -- | Embed arch instructions directly into the arrow-ized representation
-- data Lowered arch pgm x where
--     LI :: ArchInstruction arch a b -> Lowered arch pgm (Atom a b)

newtype ArchName = ArchName Text deriving newtype (Show, Eq, Ord, IsString)
newtype RegName = RegName Text deriving newtype (Show, Eq, Ord, IsString)

class Arch arch where
    type family ArchRegs arch :: K.Type -> K.Type
    type family ArchInstruction arch :: K.Type -> K.Type -> K.Type
    archName :: ArchName

    archRegName :: ArchRegs arch a -> RegName

-- -- | Dialect for instructions that have been 'assembled' into bytecode
-- data ObjectCode arch pgm x where
--     ObjectCode :: Layout (Typed pgm) a -> Layout (Typed pgm) b
--                -> Layout (ArchRegSel arch) a -> Layout (ArchRegSel arch) b
--                -> ByteString
--                -> ObjectCode arch pgm (Atom a b)
-- 
-- data ArchBranches arch pgm x where
--     ArchBranch :: SymbolName -> Layout (Typed pgm) args
--                -> pgm args b
--                -> ArchJumpTable arch labels b
--                -> ArchBranches arch pgm (Atom (args, labels) _)
-- 
--     ArchBranches :: SymbolTable (ArchLabel arch pgm) a i a
--                  -> ArchBranches arch pgm (Atom args result)
-- 
-- data BranchTerminationKind finalResult branchResult where
--     BranchTerminationJump :: BranchTerminationKind f (Value Jumped)
--     BranchTerminationYield :: BranchTerminationKind f f
-- 
-- data ArchLabel arch pgm symbols a b where
--     ArchLabel :: Layout (Typed pgm) args
--                -> BranchTerminationKind b r
--                -> pgm (args, symbols) r
--                -> ArchLabel arch pgm symbols a b
-- 

