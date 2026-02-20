module Huron.Parse.Types where

import Data.ByteString (ByteString)
import Data.Word (Word8)
import Data.Text (Text)
import Data.Ratio (Rational)

data LexState
  = LexState
  { lsPos      :: !Int
  , lsPrevChar :: !Word8
  , lsStateStack :: [LexingState]
  , lsRemaining :: !ByteString
  } deriving (Show, Eq)

data LexingState
  = LexString [Text]
    deriving (Show, Eq)

newtype Identifier = Identifier Text deriving newtype (Show, Eq, Ord)

newLexState :: ByteString -> LexState
newLexState txt =
  LexState { lsPos = 0
           , lsPrevChar = 0
           , lsStateStack = []
           , lsRemaining = txt }

data Token
  = CHAR !Word8
  | STRING !Text
  | NUMBER !Rational

  | NAME !Text
  | SYMBOL !Text
  | VARIABLE !Text

  | OBRACE | CBRACE
  | OPAREN | CPAREN
  | EQUAL | TYPE | DOT | COMMA
  | SYMSEP

  | ERROR !LexState !LexState String
  deriving (Show, Eq)


