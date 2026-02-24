module Huron.Dialects.Branch where

import Huron.Compile.Types

data BranchLoc pgm branches args r where
    BHere :: BranchLoc pgm (Label pgm args r) args r
    BFst  :: BranchLoc pgm x args r -> BranchLoc pgm (x, y) args r
    BSnd  :: BranchLoc pgm y args r -> BranchLoc pgm (x, y) args r

data JumpTarget pgm branches args r where
    Return :: JumpTarget pgm branches r r
    Branch :: BranchLoc pgm branches args r -> JumpTarget branches args r
    CondBranch :: BranchLoc pgm branches args r -> BranchLoc pgm branches args r
               -> JumpTarget pgm branches (Value Condition, args) r

data Label pgm args r' = Label (Layout (Typed pgm) args) (Layout (Typed pgm) r')

data Branch pgm x where
    LabelT    :: Label pgm args r' -> Branch pgm (Type (Label pgm args r'))

    BranchesP :: SymbolTable (BranchSym pgm) a constants a
              -> Branch pgm (Atom constants a)

    CallP     :: Layout (Typed pgm) args -> Branch pgm (Atom (Label pgm args r', args) r')

data BranchSym pgm symbols constants x where
    BranchSym :: Layout (Typed pgm) args
              -> Layout (Typed pgm) r
              -> pgm (constants, args) r
              -> JumpTarget pgm symbols r r'
              -> BranchSym pgm symbols constants (Label pgm args r')
