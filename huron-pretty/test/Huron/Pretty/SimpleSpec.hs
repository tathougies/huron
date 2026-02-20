module Huron.Pretty.SimpleSpec where

import Huron.Compile.Dialects.Arith
import Huron.Compile.Types
import Huron.Pretty

import Control.Category hiding (id)

import Test.Hspec

spec = describe "huron pretty printer" $ do
         it "correctly prints a simple dialect" $ do
           formatProgramToString (dialects @'[Arith] $
                                  atom (Constant (ty (IntT (IntType 32))) 32)) `shouldBe`
             unlines [ "%const_0 = arith.const() {constant = 32} : () -> i32" ]

         it "correctly prints structural operations" $ do
           formatProgramToString (dialects @'[Arith, StrongP, ArrowP, Compose, CartesianP] $
                                  (atom BroadcastP >>>
                                   atom (BimapP (atom (Constant (ty (IntT (IntType 32))) 32))
                                                (atom (Constant (ty (IntT (IntType 32))) 462)))))
             `shouldBe`
             unlines [ "%const_0 = arith.const() {constant = 32} : () -> i32"
                     , "%const_1 = arith.const() {constant = 462} : () -> i32" ]

         it "correctly handles dataflow operations" $ do
           formatProgramToString (dialects @'[Arith, StrongP, ArrowP, Compose, CartesianP] $
                                  (atom BroadcastP >>>
                                   atom (BimapP (atom (Constant (ty (IntT (IntType 32))) 32))
                                                (atom (Constant (ty (IntT (IntType 32))) 462))) >>>
                                   atom BroadcastP >>>
                                   atom (BimapP (atom SndP) (atom FstP)) >>>
                                   atom (Add (ty (IntT (IntType 32))))))
             `shouldBe`
             unlines [ "%const_0 = arith.const() {constant = 32} : () -> i32"
                     , "%const_1 = arith.const() {constant = 462} : () -> i32"
                     , "%add_0 = arith.add(%const_1, %const_0) : (i32, i32) -> i32" ] -- Note the flip in 0 v 1 (ordering)

         it "correctly handles composition" $ do
           formatProgramToString (dialects @'[Arith, StrongP, ArrowP, Compose, CartesianP] $
                                  (atom BroadcastP >>>
                                   atom (BimapP
                                         (atom BroadcastP >>>
                                          atom (BimapP (atom (Constant (ty (IntT (IntType 32))) 32))
                                                       (atom (Constant (ty (IntT (IntType 32))) 462))) >>>
                                          atom BroadcastP >>>
                                          atom (BimapP (atom SndP) (atom FstP)) >>>
                                          atom (Add (ty (IntT (IntType 32)))))

                                         (atom (Constant (ty (IntT (IntType 32))) 312))) >>>
                                   atom (Mul (ty (IntT (IntType 32))))))
             `shouldBe`
             unlines [ "%const_0 = arith.const() {constant = 32} : () -> i32"
                     , "%const_1 = arith.const() {constant = 462} : () -> i32"
                     , "%add_0 = arith.add(%const_1, %const_0) : (i32, i32) -> i32"
                     , "%const_2 = arith.const() {constant = 312} : () -> i32"
                     , "%mul_0 = arith.mul(%add_0, %const_2) : (i32, i32) -> i32" ]
