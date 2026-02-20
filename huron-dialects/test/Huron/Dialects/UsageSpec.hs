{-# LANGUAGE OverloadedStrings #-}

module Huron.Dialects.UsageSpec where

import Huron.Compile.Analysis
import Huron.Compile.Types
import Huron.Compile.Usage
import Huron.Dialects.Arith
import Huron.Pretty

import Data.Functor.Const
import Data.String (fromString)

import Test.Hspec

type Dialects = '[StrongP, Compose, CartesianP, ArrowP, Arith]

spec = describe "usage analysis with huron arithmetic dialect" $ do
         it "works for trivial binary operator" $ do
           let pgm :: Program Dialects (Value IntType) (Value IntType)
               pgm = broadcastP `compose` atom (Add (ty (IntT (IntType 32))))

               analyzed = usageAnalysis knownDialects (ScalarL (Typed (ty (IntT (IntType 32))))) (startAnalysis knownDialects pgm)
               s = show $
                   formatProgramWithNotesAndNames (\p -> let DataFlowAnalysis i o = getTopAnalysis p
                                                         in Just ("input " <> fromString (showUsage i) <> " output " <> fromString (showUsage o))) (ScalarL (Const (PrintOp "x" (operand "x" (ty (IntT (IntType 32))))))) analyzed

           s `shouldBe` ""
