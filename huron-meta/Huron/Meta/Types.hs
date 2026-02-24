module Huron.Meta.Types where

import qualified Data.ByteString as B
import qualified Data.ByteString.Builder as B
import qualified Data.ByteString.Lazy.Char8 as BCL
import qualified Data.ByteString.Char8 as BC
import qualified Data.ByteString.Lazy as BL
import           Data.List (intercalate)
import qualified Data.Text as T
import           Data.Word (Word8)

data Token
    = OPAREN | CPAREN | OBRACKET | CBRACKET
    | YIELDS | BAR | DOT | COLON | COMMA | STAR
    | STRING BL.ByteString | DOC BL.ByteString
    | ID B.ByteString | PLACEHOLDER B.ByteString
      deriving (Show, Eq, Ord)

data LexState
    = START
    | LEXSTRING B.Builder !LexState
    | LEXDOC    B.Builder !LexState

data Lexing
    = Lexing
    { lOffset :: !Int
    , lPrevChar :: !Word8
    , lRemaining :: !B.ByteString
    , lState :: !LexState
    }

lexing :: B.ByteString -> Lexing
lexing b = Lexing { lOffset = 0, lPrevChar = 10, lRemaining = b, lState = START }

renderTokens :: [Token] -> String
renderTokens = intercalate " " . map renderToken

renderToken :: Token -> String
renderToken OPAREN = "("
renderToken CPAREN = ")"
renderToken OBRACKET = "["
renderToken CBRACKET = "]"
renderToken YIELDS = "->"
renderToken BAR = "|"
renderToken DOT = "."
renderToken COLON = ":"
renderToken COMMA = ","
renderToken STAR = "*"
renderToken (STRING a) = show (BCL.unpack a)
renderToken (DOC _) = ""
renderToken (ID b) = BC.unpack b
renderToken (PLACEHOLDER _) = error "placeholder remains in rendering token"
