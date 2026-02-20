{
module Huron.Parse.Lex where

-- -*- mode: haskell -*-

import           Huron.Parse.Types

import qualified Data.ByteString as B
import           Data.Char (chr, ord)
import qualified Data.Text as T
import qualified Data.Text.Encoding as T
import           Data.Word (Word8)

}

$digit = 0-9
$pm    = [\+\-]
$idstart = [a-zA-Z_]
$idchar = [a-zA-Z0-9_]
$escchar = [ trvcba ]

tokens :-

<0> $white+ ;
<0> \-\-    { ignoreLine }
<0> \"      { startString }
<0> \'.\'   { character }
<0> \{      { tok OBRACE }
<0> \}      { tok CBRACE }
<0> \=      { tok EQUAL }
<0> \(      { tok OPAREN }
<0> \)      { tok CPAREN }
<0> $idstart$idchar* { identifier 0 NAME }
<0> $pm? $digit+ { number 10 }
<0> $pm? $digit* \. $digit+ { number 10 }
<0> $pm? $digit+ \. $digit* { number 10 }
<0> $pm? $digit* \. $digit+ [eE] $digit+ { number 10 }
<0> $pm? $digit+ \. $digit* [eE] $digit+ { number 10 }
<0> \!      { tok TYPE }
<0> \.      { tok DOT }
<0> \,      { tok COMMA }
<0> \@ $idstart$idchar* { identifier 1 SYMBOL }
<0> \::     { tok SYMSEP }
<0> \% $idstart$idchar* { identifier 1 VARIABLE }

<string> \\$escchar { escchar }
<string> [^\"\\]+   { stringChunk }
<string> \"         { endString STRING }

{

type AlexInput = LexState

alexGetByte :: AlexInput -> Maybe (Word8, AlexInput)
alexGetByte ls = do
  (c, t) <- B.uncons (lsRemaining ls)
  let s = ls { lsPos = lsPos ls + 1
             , lsPrevChar = c
             , lsRemaining = t }

  s `seq` pure (c, s)

alexPrevChar :: AlexInput -> Char
alexPrevChar = chr . fromIntegral . lsPrevChar

type AlexAction = T.Text -> AlexInput -> AlexInput -> Maybe (Token, AlexInput)

data NumberState = WholePart
                 | DecimalPart  !Integer
                 | MantissaPart !MSign !Integer
                   deriving Show

data MSign = SignUnknown | SignPositive | SignNegative deriving Show

digitVal :: Num a => Char -> a
digitVal c
  | c >= '0' && c <= '9' = fromIntegral (ord c - ord '0')
  | c >= 'a' && c <= 'z' = fromIntegral (ord c - ord 'a') + 10
  | c >= 'A' && c <= 'Z' = fromIntegral (ord c - ord 'A') + 10
  | otherwise = 0

number :: Integer -> AlexAction
number base t _ endSt =
  let baseRational = fromIntegral base :: Rational

      (mkSign, t') =
          case T.uncons t of
            Just ('+', t') -> (id, t')
            Just ('-', t') -> (negate, t')
            _ -> (id, t)

      (n, s) =
          T.foldl (\(n, s) c ->
                 case s of
                   WholePart
                       | c == '.' -> (n, DecimalPart 1)
                       | otherwise -> (n * baseRational + digitVal c, WholePart)
                   DecimalPart i
                       | c == 'e' || c == 'E' -> (n, MantissaPart SignUnknown 0)
                       | otherwise -> (n + digitVal c * recip (fromIntegral i :: Rational), DecimalPart (i * base))
                   MantissaPart SignUnknown 0
                       | c == '-' -> (n, MantissaPart SignPositive 0)
                       | c == '+' -> (n, MantissaPart SignNegative 0)
                   MantissaPart sign m ->
                       let sign' = case sign of { SignUnknown -> SignPositive; _ -> sign }
                       in (n, MantissaPart sign' (m * base + digitVal c))
              ) (0, WholePart) t'

      scale = case s of
                MantissaPart sgn x ->
                  let factor = 10 ^^ x
                      factor' = case sgn of { SignNegative -> recip factor; _ -> factor }
                  in (* factor')
                _ -> id

  in Just (NUMBER (mkSign . scale $ n), endSt)

tok :: Token -> AlexAction
tok t _ _ endSt = Just (t, endSt)

ignoreLine :: AlexAction
ignoreLine _ _ rem =
    let s = lsRemaining rem
        nlChar = fromIntegral (ord '\n')
        s' = B.drop 1 (B.dropWhile (/= nlChar) s)
    in continueLex rem { lsRemaining = s' }

startString :: AlexAction
startString _ _ rem =
    continueLex rem { lsStateStack = LexString []:lsStateStack rem }

stringChunk :: AlexAction
stringChunk t _ rem =
  case lsStateStack rem of
    LexString pcs:s ->
      continueLex rem { lsStateStack = LexString (t:pcs):s }
    _ -> continueLex rem { lsStateStack = LexString [t]:lsStateStack rem }

escchar :: AlexAction
escchar t st endSt =
  let c = T.head (T.drop 1 t)
      esc c = stringChunk (T.singleton c) st endSt
  in case c of
       't' -> esc '\t'
       'r' -> esc '\r'
       'n' -> esc '\n'
       'v' -> esc '\v'
       'b' -> esc '\b'
       'a' -> esc '\a'
       _ -> error "unrecognized escape"

endString :: (T.Text -> Token) -> AlexAction
endString mkTok _ _ rem =
    case lsStateStack rem of
      LexString pcs:s ->
        Just (mkTok (T.concat (reverse pcs)), rem { lsStateStack = s })
      _ -> continueLex rem

identifier :: Int -> (T.Text -> Token) -> AlexAction
identifier nDrop mkTok t _ rem =
    let tok = mkTok (T.drop nDrop t)
    in Just (tok, rem)

character :: AlexAction
character t st rem =
    let c = B.head (B.take 1 (B.drop 1 (lsRemaining st)))
    in Just (CHAR c, rem)

lsStartCode :: AlexInput -> Int
lsStartCode st =
  case lsStateStack st of
    [] -> 0
    LexString {} : _ -> string

continueLex :: AlexInput -> Maybe (Token, AlexInput)
continueLex st =
  case alexScan st (lsStartCode st) of
    AlexEOF       -> Nothing
    AlexError st  -> Just (ERROR st st "Unexpected token", st)
    AlexSkip st _ -> continueLex st
    AlexToken rem len action ->
      action (T.decodeUtf8 (B.take len (lsRemaining st))) st rem

skipWhitespace :: AlexInput -> Maybe AlexInput
skipWhitespace ls =
  case alexScan ls (lsStartCode ls) of
    AlexEOF -> Nothing
    AlexError _ -> Just ls
    AlexSkip st _ -> skipWhitespace st
    AlexToken {} -> Just ls

lexAll :: B.ByteString -> [Token]
lexAll bs =
  let go st = case continueLex st of
                Nothing -> []
                Just (tok@ERROR {}, st') -> [tok]
                Just (tok, st') -> tok:go st'
  in go (newLexState bs)

}
