module Huron.Dialects.Branch where

import Huron.Compile.Types

data Label a
data Branched

data BranchKind branches b r where
--    Br     :: BrSelector branches b -> BranchKind branches b r
    CondBr :: BranchKind branches (Value bool, (true, false)) r

data Branch pgm x where
    CondBrnchP :: Branch pgm (Atom ((Value bool, (Value (Label args), Value (Label args))), args) (Value Branched))

    BranchP :: Branch pgm (Atom (Value (Label args), args) (Value Branched))

    LabelP :: Layout (Typed pgm) a
           -> pgm a b
           -> BranchKind branches b r
           -> Branch pgm (Atom (branches, a) r)

    LabelT :: Layout (Typed pgm) a -> Branch pgm (Type (Label a))
    BranchedT :: Branch pgm (Type Branched)





