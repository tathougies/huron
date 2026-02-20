{-# LANGUAGE OverloadedStrings #-}

module Huron.Compile.GraphvizSpec where

import Huron.Compile.Types
import Huron.Compile.Graphviz

import Data.Functor.Const (Const(..))

import Test.Hspec

data TestDialect pgm x where
    TestType :: TestDialect pgm (Type Int)

    TestAdd  :: TestDialect pgm (Atom (Value Int, Value Int) (Value Int))

instance Dialect TestDialect where
    type DialectInterfaces TestDialect = '[]

    dialectName = "test"
    typeName TestType = "test"

    opPrograms _ _ TestAdd = pure TestAdd
    opDescription ds TestAdd = OpDescription { opName = "add"
                                             , opInputs =
                                                 case findDialect @TestDialect ds of
                                                   Nothing -> error "inputs"
                                                   Just d -> CombineL (ScalarL (operand "x" (TypeW d TestType))) (ScalarL (operand "y" (TypeW d TestType)))
                                             , opCalcOutput = \d l mkResult op -> do
                                                                 r <- mkResult OperandInfo { opNameTemplate = "add"
                                                                                           , opNameKind = Variable
                                                                                           , opType = TypeW d TestType }
                                                                 pure (TestAdd, ScalarL r) }

spec :: Spec
spec = describe "graphviz emitter" $ do
         it "works with an empty node" $ do
           renderAsDot @'[ArrowP] knownDialects (ScalarL (Const "test")) idP `shouldBe`
             unlines [ "digraph \"expression\" {"
                     , "n0[shape=diamond,label=<test>];"
                     , "}" ]

         it "works with a cast node" $ do
           renderAsDot @'[BuiltinP, TestDialect] knownDialects (ScalarL (Const "test")) (unrealizedConversionCastP (ScalarL (Typed (ty TestType)))) `shouldBe`
             unlines [ "digraph \"expression\" {"
                     , "n0[shape=diamond,label=<test>];"
                     , "n1[shape=none,label=<<TABLE BORDER=\"1\" CELLBORDER=\"0\" CELLSPACING=\"0\" CELLPADDING=\"4\"><TR></TR><TR><TD BORDER=\"1\">unrealized_conversion_cast</TD></TR><TR><TD BORDER=\"1\" PORT=\"n0\">res</TD></TR></TABLE>>];"
                     , "}" ]

         it "works with a broadcast input node" $ do
           renderAsDot @'[BuiltinP, TestDialect, Compose, CartesianP] knownDialects (ScalarL (Const "test")) (broadcastP `compose` atom TestAdd) `shouldBe`
             unlines [ "digraph \"expression\" {"
                     , "n0[label=<test>];"
                     , "n1;"
                     , "}" ]

         it "works with a multiple nodes" $ do
           renderAsDot @'[BuiltinP, TestDialect, Compose, CartesianP, ArrowP, StrongP] knownDialects (ScalarL (Const "test")) (broadcastP `compose` bimapP (broadcastP `compose` atom TestAdd) idP `compose` atom TestAdd) `shouldBe`
             unlines [ "digraph \"expression\" {"
                     , "n0[label=<test>];"
                     , "n1;"
                     , "}" ]
