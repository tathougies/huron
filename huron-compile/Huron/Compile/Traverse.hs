module Huron.Compile.Traverse where

import Huron.Compile.Types

import Control.Monad.State (StateT, runStateT, runState, get, put, lift)
import Control.Monad.Trans.Cont (ContT(..), runCont, runContT, shiftT, resetT)

import Data.Functor.Const (Const(..))
import Data.Functor.Product (Product(..))
import Data.Maybe (fromMaybe)
import Unsafe.Coerce (unsafeCoerce)

data ChildDir ds dir a b where
    ChildDir :: dir -> ChildDir ds dir a b
type instance ProgramDialects (ChildDir ds dir) = ds

data WalkPos pgm dir where
    -- | At an operation, we can:
    --     * replace the operation
    --     * choose to go in one direction or another (potentially multiple ... TODO later)
    --     * choose to go into the parent operation
    --     * descend into a child region
    OperationP :: op (ChildDir (ProgramDialects pgm) dir) (Atom a b) -- ^ the operation, and directions to go should you want to enter one region or another
               -> (pgm a b -> dir) -- ^ replace the operation and come back here
               -> dir              -- ^ go back to the parent
--               -> dir              -- ^ continue to the next logical op
               -> Layout (Const dir) a -- ^ continue backwards in the data flow
               -> Layout (Const dir) b -- ^ continue forwards in the data flow
               -> WalkPos pgm dir

type WalkFunc pgm m = forall dir. WalkPos pgm dir -> m dir

data NumberedPgm pgm a b = NumberedPgm Int (pgm a b) deriving Show
type instance ProgramDialects (NumberedPgm pgm) = ProgramDialects pgm

numberSubPrograms :: Dialect op => op pgm (Atom a b) -> op (NumberedPgm pgm) (Atom a b)
numberSubPrograms op =
    let (op', _) = runState (opPrograms (pure . liftTypeProgram) (\x -> get >>= \n -> put (n + 1) >> pure (NumberedPgm n x)) op) 0
    in op'

mkChildDirs :: Dialect op
            => DialectSet dialects
            -> Layout (Const (Dir (Program dialects) m dir a b)) a
            -> Layout (Const (Dir (Program dialects) m dir a b)) b
            -> Int
            -> Program dialects a1 b1
            -> op (Program dialects) (Atom a b)
            -> (Layout (Const (Dir (Program dialects) m dir a b)) a1,
                Layout (Const (Dir (Program dialects) m dir a b)) b1)
mkChildDirs ds inc out n p op =
  case opDescription op of
    OpDescription _ mkOutputLayout ->
        let (finalOut, (mInc, mOut)) =
                flip runState (Nothing, Nothing) $
                mkOutputLayout inc
                  -- Anything produced in this op...
                  (\_ -> pure (Const (ReplaceD p)))

                  (fmapProgram (\_ -> error "don't look")
                   (\(NumberedPgm n' p') ->
                        GetProgramStructure $ \inc ->
                        if n' == n
                        then do
                          -- Register the incoming data here as something that was read by the called for operation
                          (oldInc, out) <- get
                          case oldInc of
                            Nothing -> put (Just (unsafeCoerce inc), out) -- TODO unsafeCoerce....
                            Just {} -> error "Error on op: a subprogram cannot be invoked twice"

                          -- Now we trace the program at this index.
                          -- what we want to do is find all users of this operation
                          getProductions p' (fmapLayout (\_ -> Const (ReplaceD p)) inc)
                        else _)
                   (numberSubPrograms op))
        in (fromMaybe (error "No incoming layout captured") mInc,
            _ )

walk :: forall m dialects dir a b
      . Monad m
     => DialectSet dialects
     -> WalkFunc (Program dialects) m
     -> Layout (Const dir) a -> Layout (Const dir) b
     -> Program dialects a b -> m (Maybe dir, Program dialects a b)
walk ds f inc out p@(AtomP l op) =
  case getDialectFromSet ds l of
    Dict @(Dialect op) | OpDescription inputLayout mkOutputLayout <- opDescription op -> do
      -- Visit this operation

      -- Here are the subtleties:
      --
      -- We provide several directions of travel.
      -- We mainly need to figure out how to stop 'here'
      --
      -- We first present the 'f' function a description of our
      -- current location. It can choose to stay here and replace us,
      -- go up to the parent, or choose to proceed in one of the
      -- directions given to us from our parent.
      --
      -- At the end we produce a descrition of the direction we want
      -- to proceed, as well as the new version of the program.
      --
      -- The main subtety occurs when we descend into our child
      -- regions. Child regions may or may not produce their own
      -- values. This structure is provided in the mkOutputLayout
      -- function.
      let numberedOp = numberSubPrograms op
          inc' = fmapLayout (Const . LiftedD p . getConst) inc
          out' = fmapLayout (Const . LiftedD p . getConst) out
          childDirs' = fmapProgram liftTypeProgram
                         (\(NumberedPgm n pgm) -> ChildDir (ChildD n))
                         numberedOp

      nextDir <- f (OperationP childDirs'
                    ReplaceD
                    (ParentD p)
                    inc'
                    out')

      let applyDir :: forall op a' b'
                    . Dialect op
                   => Located dialects op
                   -> op (NumberedPgm (Program dialects)) (Atom a' b') -> Dir (Program dialects) m dir a b -> m (Maybe dir, Program dialects a b)
          applyDir l _ (LiftedD p' next) = pure (Just next, p')
          applyDir l _ (ParentD p') = pure (Nothing, p')
          applyDir l _ (DoneD p') = pure (Nothing, p')
          applyDir l _ (ReplaceD p') = walk ds f inc out p'
          applyDir l numberedOp (ChildD childNum) =
            flip runContT (\p -> pure (Nothing, AtomP l p)) $
              opPrograms (pure . liftTypeProgram)
                        (\(NumberedPgm n pgm) ->
                           if n == childNum
                           -- descend into this child
                           then do
                             let (inc'', out'') = mkChildDirs ds inc' out' childNum pgm op
                             (mDir, pgm') <- lift (walk ds f inc'' out'' pgm) -- TODO unsafe...
                             case mDir of
                               Nothing  -> pure pgm'
                               Just dir -> ContT $ \mkPgm -> do
                                             (_, pgm''@(AtomP l op')) <- mkPgm pgm'
                                             case getDialectFromSet ds l of
                                               Dict -> applyDir l (numberSubPrograms op') dir
                           else pure pgm)
                        numberedOp

      applyDir l numberedOp nextDir

data Dir pgm m baseDir a b where
    LiftedD :: pgm a b -> baseDir -> Dir pgm m baseDir a b
    ReplaceD :: pgm a b -> Dir pgm m baseDir a b
    ChildD :: !Int
           -> Dir pgm m baseDir a b
    ParentD :: pgm a b -> Dir pgm m baseDir a b
    DoneD :: pgm a b -> Dir pgm m baseDir a b
