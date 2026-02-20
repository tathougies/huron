`xdelete-fie{-# LANGUAGE OverloadedStrings #-}

module Huron.Compile.Dialects.Arith where

import           Huron.Compile.Types

import           Data.Bits
import           Data.Functor.Const (Const(..))
import           Data.Int
import qualified Data.Kind as K
import           Data.Word

newtype IntType = IntType BitWidth deriving (Show, Eq, Ord)

type BitWidth = Int

type family Constant x :: K.Type

type Byte = Word8

class ArithType x where
    serializeLE :: x -> Constant x -> [Byte]
    formatConstant :: x -> Constant x -> String
    validateConstant :: x -> Constant x -> Bool

    toAttribute :: x -> Constant x -> SomeAttrVal

type instance Constant IntType = Integer
instance ArithType IntType where
    serializeLE (IntType bw) c =
        let bytes = (bw + 7) `div` 8

            go 0 _ = []
            go n c' =
                fromIntegral (c' .&. 0xFF):go (n - 1) (c' `shiftR` 8)
        in go bytes c
    formatConstant _ c = show c
    validateConstant (IntType bw) c =
        ((1 `shiftL` bw) - 1 .&. c) == c

    toAttribute _ c = SomeAttrVal (IntegerAttr c)

data Arith pgm a where
    Add :: Types pgm a -> Arith pgm (Atom (Value a, Value a) (Value a))
    Sub :: Types pgm a -> Arith pgm (Atom (Value a, Value a) (Value a))
    Mul :: Types pgm a -> Arith pgm (Atom (Value a, Value a) (Value a))
    Div :: Types pgm a -> Arith pgm (Atom (Value a, Value a) (Value a))

    Constant :: ArithType ty => Types pgm ty -> Constant ty -> Arith pgm (Atom a (Value ty))

    IntT :: IntType -> Arith pgm (Type IntType)

instance ConcreteSyntax Arith where
    concreteSyntax =
      asum [ binOpP "add" Add ]
      where
        binOpP nm c =
          op nm $ do
            a <- operand
            ","
            b <- operand
            ":"
            t <- type_
            pure (ParsedOp (a *** b) (c t))

instance Dialect Arith where
    type DialectInterfaces Arith = '[ConcreteSyntax]
    dialectName = "arith"

    opName Add {} = "add"
    opName Sub {} = "sub"
    opName Mul {} = "mul"
    opName Div {} = "div"
    opName Constant {} = "const"

    ops = declOp "name"

    typeName IntT {} = "int"
    typeDescriptor (IntT x) = x

    opPrograms fTy _ (Add ty) = Add <$> fTy ty
    opPrograms fTy _ (Sub ty) = Sub <$> fTy ty
    opPrograms fTy _ (Mul ty) = Mul <$> fTy ty
    opPrograms fTy _ (Div ty) = Div <$> fTy ty
    opPrograms fTy _ (Constant ty x) = Constant <$> fTy ty <*> pure x

    opKind (Add ty) = binInfo ty "add"
    opKind (Sub ty) = binInfo ty "sub"
    opKind (Mul ty) = binInfo ty "mul"
    opKind (Div ty) = binInfo ty "div"
    opKind (Constant ty _) = primInfo (error "blah") (ScalarL (Const (operand "const" ty)))

    opAttributes dialects f c@(Constant (TypeW l ty) x) =
        case getDialectFromSet dialects l of
          Dict ->
              c <$ case toAttribute (typeDescriptor ty) x of { SomeAttrVal x' -> f (Attr "constant" x') }
    opAttributes _ f x = pure x

    opDescription (Add ty) = binOp "add" ty
    opDescription (Sub ty) = binOp "sub" ty
    opDescription (Mul ty) = binOp "mul" ty
    opDescription (Div ty) = binOp "div" ty
    opDescription (Constant ty _) =
        OpDescription (XL AnyL)
                      (\_ mkResult _ ->
                         ScalarL <$> mkResult OperandInfo { opNameTemplate = "const"
                                                          , opType = ty })

binOp nm ty =
    OpDescription
    { opName = nm
    , opInputs = CombineL (ScalarL (Const (OperandInfo "x" ty)))
                          (ScalarL (Const (OperandInfo "y" ty)))
    , opCalcOutput = \_ mkResult _ ->
                     ScalarL <$> mkResult OperandInfo { opNameTemplate = nm
                                                      , opType = ty }
    }

--    opArgInfo opInfo (Add ty) _ = pure $ binArgs opInfo ty
--    opArgInfo opInfo (Sub ty) _ = pure $ binArgs opInfo ty
--    opArgInfo opInfo (Mul ty) _ = pure $ binArgs opInfo ty
--    opArgInfo opInfo (Div ty) _ = pure $ binArgs opInfo ty
--    opArgInfo opInfo (Constant _ _) _ = error "const" --pure IgnoreL
--
--    opResInfo opInfo (Add ty) _ = pure $ scalarResult opInfo "add" ty
--    opResInfo opInfo (Sub ty) _ = pure $ scalarResult opInfo "sub" ty
--    opResInfo opInfo (Mul ty) _ = pure $ scalarResult opInfo "mul" ty
--    opResInfo opInfo (Div ty) _ = pure $ scalarResult opInfo "div" ty
--    opResInfo opInfo (Constant ty _) _ = pure $ scalarResult opInfo "const" ty

binArgs opInfo ty = CombineL (ScalarL (opInfo $ operand "x" ty))
                             (ScalarL (opInfo $ operand "y" ty))
scalarResult opInfo nm ty = ScalarL (opInfo $ operand nm ty)

binInfo ty nm =
    primInfo (binArgs Const ty)
             (scalarResult Const nm ty)
