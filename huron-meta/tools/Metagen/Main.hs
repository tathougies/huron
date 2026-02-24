module Main where

import Huron.Meta.Grammar
import Huron.Meta.Check
import Huron.Meta.HsGen

import qualified Data.ByteString as B
import Data.List (intercalate)

import Language.Haskell.TH (ppr)

import System.Environment (getArgs)

main :: IO ()
main = do
  [bs] <- getArgs
  b <- B.readFile bs

  case parseDialect b of
    Left (Left e) -> putStrLn ("Lex error " ++ show e)
    Left (Right e) -> putStrLn ("Parse error\n" ++ show e)
    Right ds ->
      case checkDialect ds of
        Left es -> putStrLn ("Check errors\n" ++ intercalate "\n" (map show es))
        Right rd -> do
          decs <- (++) <$> defineDialect rd <*> declDialect rd

          putStrLn (show (ppr decs))
