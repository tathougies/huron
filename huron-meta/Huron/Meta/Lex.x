{
{-# LANGUAGE OverloadedStrings #-}
module Huron.Meta.Lex where

-- -*- mode: haskell -*-

import           Huron.Meta.Types

import qualified Data.ByteString as B
import qualified Data.ByteString.Builder as B
import qualified Data.ByteString.Lazy as BL
import           Data.Char (chr)
import           Data.Word (Word8)
}

$escchar = [ trvcba ]
$idstart = [a-zA-Z_]
$idchar = [a-zA-Z0-9_\'\-]

tokens :-

<0, nl> $white+;
<0, nl> \% { ignoreLine }
<nl> \%\% { addDocString }

<doc> \%\% { addDocString }
<doc> . { finishDocString }

<0,nl> {
  \( { t OPAREN }
  \) { t CPAREN }
  \[ { t OBRACKET }
  \] { t CBRACKET }
  : { t COLON }
  \-\> { t YIELDS }
  \| { t BAR }
  \. { t DOT }
  \, { t COMMA }
  \* { t STAR }
  $idstart$idchar* { identifier ID }
  \$$idstart$idchar* { identifier PLACEHOLDER }
  \" { transition (LEXSTRING mempty) }
}

<string> [^\"\\]+ { stringChunk }
<string> \\$escchar { escChar }
<string> \" { endString }

{

type AlexInput = Lexing
type AlexAction = B.ByteString -> AlexInput -> AlexInput -> LexResult
type LexResult = Either LexError (Maybe (Token, AlexInput))
data LexError = UnexpectedToken !Int | InvalidEscape B.ByteString !Int | UnfinishedString !Int deriving Show

alexGetByte :: Lexing -> Maybe (Word8, Lexing)
alexGetByte ls = do
  (c, t) <- B.uncons (lRemaining ls)
  let o = lOffset ls + 1
  o `seq` pure (c, ls { lOffset = o, lRemaining = t, lPrevChar = c})

skipLine :: Lexing -> Lexing
skipLine l = case alexGetByte l of
              Just (10, l') -> l'
              Just (_, l') -> skipLine l'
              Nothing -> l

ignoreLine :: AlexAction
ignoreLine _ _ final =
    continue (skipLine final)

--prettyError :: LexError -> String
--prettyError (UnexpectedToken !Int) 

lexStartCode :: Lexing -> Int
lexStartCode Lexing { lState= s, lPrevChar = c } =
    case (s, c) of
      (START, 10) -> nl
      (START, _) -> 0
      (LEXSTRING {}, _) -> string
      (LEXDOC {}, _) -> doc

identifier :: (B.ByteString -> Token) -> AlexAction
identifier mk ident _ final = Right (Just (mk ident, final))

t :: Token -> AlexAction
t token _ _ final =
    Right (Just (token, final))

retry, transition :: (LexState -> LexState) -> AlexAction
transition mkSt _ _ final = transition' mkSt final
retry mkSt _ start _ = transition' mkSt start

transition' :: (LexState -> LexState) -> Lexing -> LexResult
transition' mkSt final =
    let st = mkSt (lState final)
    in st `seq` continue final { lState = st }

endString :: AlexAction
endString _ _ final =
  case lState final of
    LEXSTRING b n -> Right (Just (STRING (B.toLazyByteString b), final { lState = n}))
    _ -> Right (Just (STRING mempty, final))

stringChunk :: AlexAction
stringChunk chunk =
  transition (\case
               LEXSTRING b n -> LEXSTRING (b <> B.byteString chunk) n
               st -> LEXSTRING (B.byteString chunk) st) chunk

escChar :: AlexAction
escChar chunk st final
  | Just (_, chunk') <- B.uncons chunk,
    Just (c, e) <- B.uncons chunk',
    B.null e =
      case chr (fromIntegral c) of
        't' -> stringChunk "\t" st final
        'r' -> stringChunk "\r" st final
        'n' -> stringChunk "\n" st final
        'b' -> stringChunk "\b" st final
        'a' -> stringChunk "\a" st final
  | otherwise = Left (InvalidEscape chunk (lOffset final))

addDocString :: AlexAction
addDocString _ _ final =
    let final' = skipLine final
        docLen = B.length (lRemaining final) - B.length (lRemaining final')
        doc = B.take docLen (lRemaining final)
    in case lState final' of
         LEXDOC b n -> continue (final' { lState = LEXDOC (b <> B.byteString doc) n })
         st -> continue (final' { lState = LEXDOC (B.byteString doc) st })

finishDocString :: AlexAction
finishDocString _ final _ =
    case lState final of
      LEXDOC b n -> Right (Just (DOC (B.toLazyByteString b), final { lState = n }))
      _ -> Right (Just (DOC mempty, final))

continue :: Lexing -> LexResult
continue st =
  case alexScan st (lexStartCode st) of
    AlexEOF -> finishState st
    AlexError st -> Left (UnexpectedToken (lOffset st))
    AlexSkip st _ -> continue st
    AlexToken rem len action ->
      action (B.take len (lRemaining st)) st rem

finishState :: Lexing -> LexResult
finishState st =
    case lState st of
      LEXDOC b n -> Right (Just (DOC (B.toLazyByteString b), st { lState = n }))
      LEXSTRING {} -> Left (UnfinishedString (lOffset st))
      _ -> Right Nothing

lex :: B.ByteString -> Either LexError [(Int, Token)]
lex b = go (lexing b) id
  where
    go st a =
        continue st >>= \case
          Nothing -> pure (a [])
          Just (t, st') -> go st' (a . ((lOffset st, t):))

}
