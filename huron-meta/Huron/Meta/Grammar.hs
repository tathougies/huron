
{-# LANGUAGE OverloadedStrings #-}

-- | Recursive descent parser for Huron Grammar definitions
module Huron.Meta.Grammar where

import           Prelude hiding (lex)

import           Huron.Meta.Lex (LexError(..), lex)
import           Huron.Meta.Types

import           Control.Monad (void)

import qualified Data.ByteString.Char8 as B
import           Data.Foldable (find)
import           Data.Maybe (fromMaybe)
import           Data.String (IsString)
import qualified Data.Text as T
import qualified Data.Text.Encoding as T
import           Data.Void (Void)

import           Text.Megaparsec
  ( Parsec, ParseErrorBundle
  , between
  , choice
  , eof, sepBy1
  , many, some, optional
  , runParser
  , satisfy, token
  , try, label
  , (<|>), (<?>)
  )

data Documentation = Documented T.Text | Undocumented deriving Show

data DialectSpec
 = DialectSpec
 { dsName        :: Identifier
 , dsDoc         :: Documentation
 , dsValueTypes  :: [ ValueType ]
 , dsNativeTypes :: [ NativeType ]
 , dsOps         :: [ OpDesc ]
 } deriving Show

data Attr = Attr Identifier [Token] deriving Show

lookupAttr :: Identifier -> [Attr] -> Maybe [Token]
lookupAttr nm as = do
  Attr _ v <- find (\(Attr nm' _) -> nm == nm') as
  pure v

data Set where
    -- | unit set (ie, ())
    SetEmpty :: Set
    SetPair :: Set -> Set -> Set

    -- | arrow set a -> b
    SetArrow :: Set -> Set -> Set

    -- | The kind of any composite form
    SetStar :: Set

    -- | The kind of valuetypes in our dialect
    SetType :: Set

    SetRef :: Maybe Identifier -> Identifier -> Set
    SetGlobal :: Maybe Identifier -> Identifier -> Set

deriving instance Show Set

data OpArrow = OpArrow OpType OpType deriving Show

data OpType where
    OpTypeNamed :: Identifier -> Set -> OpType
    OpTypePair :: OpType -> OpType -> OpType
    OpTypeSet :: Set -> OpType
deriving instance Show OpType

newtype Identifier = Identifier T.Text deriving newtype (Show, IsString, Eq)
data ValueType
    = ValueType Documentation Context Identifier [Attr] deriving Show

data NativeType
    = NativeType Documentation Identifier [Attr] deriving Show

data OpDesc
    = OpDesc Documentation Context Identifier OpArrow [Attr] deriving Show

type P = Parsec Void [(Int, Token)]
type ParseError = ParseErrorBundle [(Int, Token)] Void

newtype Context = Context [ForAll] deriving newtype Show
data ForAll = ForAll !Identifier !Set deriving Show

parseDialectFromTokens :: [(Int, Token)] -> Either ParseError DialectSpec
parseDialectFromTokens ts = runParser (dialectP <* eof) "<tokens>" ts

parseDialect :: B.ByteString -> Either (Either LexError ParseError) DialectSpec
parseDialect b =
    case lex b of
      Left e -> Left (Left e)
      Right toks ->
          case parseDialectFromTokens toks of
            Left e -> Left (Right e)
            Right ds -> Right ds

tok :: B.ByteString -> P ()
tok t = try (void (satisfy (\tok -> case tok of { (_, ID b) -> b == t; _ -> False }) <?> B.unpack t))

documentation :: P Documentation
documentation = Documented <$> token (\tok -> case tok of { (_, DOC b) -> pure (T.decodeUtf8 (B.toStrict b)); _ -> Nothing}) mempty <|> pure Undocumented

identifier :: P Identifier
identifier = Identifier <$>
             token (\t -> case t of { (_, ID b) -> Just (T.decodeASCII b); _ -> Nothing }) mempty

cparen, oparen, star, comma, obracket, cbracket, bar, colon, dot :: P ()
dot = void (satisfy (\t -> case t of { (_, DOT) -> True; _ -> False }) <?> "dot")
colon = void (satisfy (\t -> case t of { (_, COLON) -> True; _ -> False }) <?> "colon")
comma = void (satisfy (\t -> case t of { (_, COMMA) -> True; _ -> False }) <?> "comma")
bar = void (satisfy (\t -> case t of { (_, BAR) -> True; _ -> False }) <?> "bar")
cbracket = void (satisfy (\t -> case t of { (_, CBRACKET) -> True; _ -> False }) <?> "]")
obracket = void (satisfy (\t -> case t of { (_, OBRACKET) -> True; _ -> False }) <?> "[")
star = void (satisfy (\t -> case t of { (_, STAR) -> True; _ -> False }) <?> "*")
cparen = void (satisfy (\t -> case t of { (_, CPAREN) -> True; _ -> False }) <?> ")")
oparen = void (satisfy (\t -> case t of { (_, OPAREN) -> True; _ -> False }) <?> "(")
yields = void (satisfy (\t -> case t of { (_, YIELDS) -> True; _ -> False }) <?> "->")

parens, brackets :: P a -> P a
brackets = between obracket cbracket
parens = between oparen cparen

forAll :: P Context
forAll = brackets (Context <$> sepBy1 varDecl comma) <?> "context"

varDecl :: P ForAll
varDecl = ForAll <$> (identifier <* colon) <*> set

opType :: P OpType
opType = start <?> "operation lhs/rhs"
  where
    start = parens parenOpType <|> unnamed

    parenOpType = do
      p <- prim
      choice [ do { comma
                  ; q <- prim
                  ; pure (OpTypePair p q) }
             , pure p ]

    unnamed = OpTypeSet <$> scalarSet

    prim = try named <|> unnamed <|> parens parenOpType

    named = do
      nm <- identifier
      colon
      t <- baseSet
      pure (OpTypeNamed nm t)

opArrow :: P OpArrow
opArrow = OpArrow <$> (opType <* yields) <*> opType

baseSet :: P Set
baseSet = parens (SetPair <$> (set <* comma) <*> set) <|> scalarSet <?> "set"

scalarSet :: P Set
scalarSet = choice [ SetStar <$ star
                   , SetType <$ tok "type"
                   , SetEmpty <$ try (oparen *> cparen) <?> "()"
                   , do { nm <- identifier
                        ; choice [ do { b <- try (dot *> identifier)
                                      ; pure (SetRef (Just nm) b) }
                                 , pure (SetRef Nothing nm) ] }
                   ]

set :: P Set
set = do
  b <- baseSet
  choice [ SetArrow b <$> (yields *> baseSet)
         , pure b
         ]

dialectP :: P DialectSpec
dialectP = go
  where
    go = do
      d <- documentation
      nm <- fromMaybe "" <$> optional (tok "dialect" *> identifier <* dot)
      specs (DialectSpec nm d [] [] [])

    specs st = choice [ spec st >>= specs
                      , pure st ]

    spec st = do
      d <- documentation
      choice [ do { n <- nativetype d
                  ; pure st { dsNativeTypes = n:dsNativeTypes st} }
             , do { f <- forAll <|> pure (Context [])
                  ; choice [ do { v <- valuetype f d
                                ; pure st { dsValueTypes = v:dsValueTypes st } }
                           , do { o <- opdesc f d
                                ; pure st { dsOps = o:dsOps st } }
                           ] }
             ]

    nativetype d =
        label "nativetype" $ do
          tok "nativetype"
          tyName <- identifier
          attrs <- attrList
          dot
          pure (NativeType d tyName attrs)

    valuetype c d =
        label "valuetype" $ do
          tok "valuetype"
          tyName <- identifier
          attrs <- attrList
          dot
          pure (ValueType d c tyName attrs)

    opdesc c d =
        label "operation description" $ do
          tok "op"
          opname <- identifier
          colon
          a <- opArrow
          attrs <- attrList
          dot
          pure (OpDesc d c opname a attrs)

attrList :: P [Attr]
attrList = many $
           label "attribute" $ do
             try bar
             nm <- identifier <?> "attribute name"
             colon
             v <- attrValue
             pure (Attr nm v)

attrValue :: P [Token]
attrValue = some (fmap snd $
                  satisfy (\t -> case t of
                                   (_, DOT) -> False
                                   (_, BAR) -> False
                                   _ -> True)) <?> "attribute value"

