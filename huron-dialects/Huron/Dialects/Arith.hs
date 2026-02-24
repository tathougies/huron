{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE OverloadedStrings #-}

module Huron.Dialects.Arith where

import           Huron.Check.Types
import           Huron.Compile.Types
import           Huron.Parse
import           Huron.Pretty

import           Control.Applicative (Alternative(..), asum)
import           Control.Monad (guard)

import           Data.Bits
import           Data.Functor.Const (Const(..))
import           Data.Int
import qualified Data.Kind as K
import           Data.String (fromString)
import           Data.Text (Text)
import qualified Data.Text as T
import           Data.Typeable ((:~:)(..), Proxy(..))
import           Data.Word
import           Debug.Trace (trace)

newtype IntType = IntType BitWidth deriving (Show, Eq, Ord)

type BitWidth = Int

type family Constant x :: K.Type

type Byte = Word8

class ArithType x where
    serializeLE :: x -> Constant x -> [Byte]
    formatConstant :: x -> Constant x -> String
    validateConstant :: x -> Constant x -> Bool

    constantFromRational :: x -> Rational -> Maybe (Constant x)

    toAttribute :: x -> Constant x -> SomeAttrVal

class HasArithTypes (dialect :: DialectKind) where
    arithTypeWitness :: dialect pgm (Type a) -> Maybe (a, Dict (ArithType a))

instance HasArithTypes Arith where
    arithTypeWitness (IntT ty) = Just (ty, Dict)
    arithTypeWitness _ = Nothing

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
        (((1 `shiftL` bw) - 1) .&. c) == c

    toAttribute _ c = SomeAttrVal (IntegerAttr c)

    constantFromRational ty c = do
       let c' = round c
       guard (c == fromIntegral c')
       guard (validateConstant ty c')
       pure c'

data Arith pgm a where
    Add      :: Types (ProgramDialects pgm) a -> Arith pgm (Atom (Value a, Value a) (Value a))
    Sub      :: Types (ProgramDialects pgm) a -> Arith pgm (Atom (Value a, Value a) (Value a))
    Mul      :: Types (ProgramDialects pgm) a -> Arith pgm (Atom (Value a, Value a) (Value a))
    Div      :: Types (ProgramDialects pgm) a -> Arith pgm (Atom (Value a, Value a) (Value a))

    Constant :: ArithType ty => Types (ProgramDialects pgm) ty -> Constant ty -> Arith pgm (Atom a (Value ty))

    IntT     :: IntType -> Arith pgm (Type IntType)

instance PrettyType Arith where
    prettyType (IntT (IntType n)) = "!arith.i" <> fromString (show n)

instance ConcreteSyntax Arith where
    concreteTypeSyntax = do
      nm <- thisOpName
      case T.uncons nm of
        Just ('i', nm') ->
            pure (SomeDialectType (IntT (IntType (read (T.unpack nm')))))
        Nothing -> fail "Unexpected type name"
    concreteSyntax =
      asum [ binOpP "add" Add
           , binOpP "sub" Sub
           , binOpP "mul" Mul
           , binOpP "div" Div
           , constant ]
      where
        constant :: forall p ds i. (HuronParser p ds Arith i, KnownDialects ds) => p (ParsedOp ds Arith i)
        constant = opP "constant" $ do
                     n <- numberP
                     token ":"
                     SomeProgramType t@(TypeW l dt) <- typeP

                     ds <- allDialects
                     Dict @(Dialect typed) <- pure (getDialectFromSet ds l)

                     case queryInterface @HasArithTypes (Proxy @typed) of
                       Just Dict ->
                         case arithTypeWitness dt of
                           Just (typeDesc, Dict) ->
                             case constantFromRational typeDesc n of
                               Just c -> do
                                   pds <- parseDialects
                                   pure (ParsedOp (AtomP (arrowDialect pds) IdP) (Constant t c)) -- TODO
                               Nothing -> fail "Invalid constant"
                           Nothing -> fail "Not an arithmatic constant"
                       Nothing -> fail "Could not get arith constant"
        binOpP :: forall p ds i
                . (HuronParser p ds Arith i, KnownDialects ds)
               => String -> (forall a pgm. Types ds a -> Arith (Program ds) (Atom (Value a, Value a) (Value a)))
               -> p (ParsedOp ds Arith i)
        binOpP nm c =
          opP nm $ do
            SomeOperand at a <- operandP
            token ","
            SomeOperand bt b <- operandP
            token ":"
            SomeProgramType t <- typeP

            ds <- allDialects
            Refl <- matchType ds at t
            Refl <- matchType ds bt t

            pds <- parseDialects
            pure (ParsedOp (AtomP (composeDialect pds) (ComposeP (AtomP (cartesianDialect pds) BroadcastP) (AtomP (strongDialect pds) (BimapP a b))))
                           (c t))

instance Dialect Arith where
    type DialectInterfaces Arith = '[HasArithTypes, ConcreteSyntax, PrettyType]
    dialectName = "arith"

    typeName IntT {} = "int"
    typeDescriptor (IntT x) = x
    matchDialectType _ (IntT x) (IntT y) | x == y = pure Refl
    matchDialectType _ _ _ = empty
    typeSubtypes _ (IntT x) = pure (IntT x)

    opPrograms fTy _ (Add ty) = Add <$> fTy ty
    opPrograms fTy _ (Sub ty) = Sub <$> fTy ty
    opPrograms fTy _ (Mul ty) = Mul <$> fTy ty
    opPrograms fTy _ (Div ty) = Div <$> fTy ty
    opPrograms fTy _ (Constant ty x) = Constant <$> fTy ty <*> pure x

    opAttributes dialects f c@(Constant (TypeW l ty) x) =
        case getDialectFromSet dialects l of
          Dict ->
              c <$ case toAttribute (typeDescriptor ty) x of { SomeAttrVal x' -> f (Attr "constant" x') }
    opAttributes _ f x = pure x

    opDescription _ (Add ty) = binOp "add" ty
    opDescription _ (Sub ty) = binOp "sub" ty
    opDescription _ (Mul ty) = binOp "mul" ty
    opDescription _ (Div ty) = binOp "div" ty
    opDescription _ (Constant ty _) =
        OpDescription "constant" (XL AnyL)
                      (\_ _ mapType mkResult go -> do
                         out <- ScalarL <$> mkResult OperandInfo { opNameTemplate = "const"
                                                                 , opNameKind = Variable
                                                                 , opType = ty }
                         pure (fmapProgram mapType (error "absurd") go, out))

binOp nm ty =
    OpDescription
    { opName = OpName nm
    , opInputs = CombineL (ScalarL (operand "x" ty))
                          (ScalarL (operand "y" ty))
    , opCalcOutput = \_ _ mapType mkResult go -> do
                       out <- ScalarL <$> mkResult OperandInfo { opNameTemplate = VarName nm
                                                               , opNameKind = Variable
                                                               , opType = ty }
                       pure (fmapProgram mapType (error "absurd") go, out)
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


-- Checks

-- arithTyModel :: TyModel Arith
-- arithTyModel = tyModel [defType (\f x -> case x of
--                                            IntT (IntType n) -> IntT <$> f (nat n))]

--arithSemantics :: HasDialect Arith ds => Semantics ds
--arithSemantics = semantics $ do
--                   -- Define the value type for IntT
--                   val VPNat (\n -> ty (IntT . IntType . BitWidth <$> n))

