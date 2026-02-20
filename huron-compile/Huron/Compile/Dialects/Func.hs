module Huron.Compile.Dialects.Func where

import           Huron.Compile.Types

import qualified Data.Kind as K
import           Data.Text (Text)
import           Data.Void (Void)

newtype FunctionName = FunctionName Text deriving newtype (Show, Eq, Ord)

data FuncP pgm a where
    FuncEnv :: [SomeFunctionDefinition pgm] -> FuncP pgm (Atom () Void)

data SomeFunctionDefinition pgm where
    SomeFunctionDefinition :: FunctionDefinition pgm args result -> SomeFunctionDefinition pgm

data FunctionDefinition pgm args result where
    Function :: FunctionName -> ArgSig (Types pgm) args -> pgm args b -> FunctionDefinition pgm () Void

data ArgSig types args where
    EmptyArgSig :: ArgSig types ()
    AddArg :: types ty -> ArgSig types args -> ArgSig types (Value ty,args)

data BranchP pgm a where
    Branches :: BranchSpec pgm branches a b -> BranchP pgm (Atom a b)

    Br       :: BranchP pgm (Atom (Branch a b, a) b)

data BranchSpec pgm branches a b where
    BranchSpec :: MkBranchSpec pgm branches branches a b -> BranchSpec pgm branches a b

data MkBranchSpec pgm branches cur a b where
    NoBranches :: MkBranchSpec pgm branches () a b
    MkBranchSpec :: pgm (branches, a) b -> MkBranchSpec pgm branches cur a' b -> MkBranchSpec pgm branch (Branch a b, cur) a b

data Branch a b :: K.Type



