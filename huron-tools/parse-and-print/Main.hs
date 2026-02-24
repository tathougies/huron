module Main where

import           Huron.Compile.Graphviz
import           Huron.Compile.Types
import           Huron.Dialects.Arith
import           Huron.Dialects.StructuredControlFlow
import           Huron.Dialects.Func
import           Huron.Parse
import           Huron.Pretty

import           Control.Monad (forM_)
import qualified Data.ByteString.Char8 as B

import           Options.Applicative

import           System.Exit
import           System.IO (getContents)
import           System.Process

data OutputMode = Pretty | Graphviz | Raw deriving Show

data Options
    = Options
    { mode :: OutputMode
    , gvOut :: Maybe String
    }

parser = Options <$> asum [ flag' Graphviz (long "graphviz" <> help "Output .dot format graphviz")
                          , flag' Pretty (long "pretty" <> help "Pretty-print using default pretty printer")
                          , flag' Raw (long "raw" <> help "Dump output as arrow")
                          , pure Pretty ]
                 <*> optional (strOption (long "run-graphviz" <> help "run graphviz and produce the output file" <> metavar "OUTPUT"))

main :: IO ()
main = do
    opts <- execParser (info (parser <**> helper) (fullDesc <> progDesc "Parse and print huron source" <> header "parse-and-print - simple huron parser"))
    input <- getContents
    let ds :: DialectSet '[StructuredControlFlow, Arith, Func, Compose, StrongP, ArrowP, CartesianP, BuiltinP]
        ds = knownDialects
    case parseWithByteString (B.pack input) (parseHuron ds Here) of
      Nothing -> putStrLn "Failed"
      Just (SomeTypedProgram l p) -> do
         case mode opts of
           Pretty -> -- putStrLn ("Dump: " ++ dumpProgram ds p) >>
                     putStrLn (formatProgramToString p)
           Raw -> putStrLn (dumpProgram knownDialects p)
           Graphviz -> do
             let gv = renderAsDot ds EmptyL p
             case gvOut opts of
               Nothing -> putStrLn gv
               Just out -> do
                 (ec, _, err) <- readProcessWithExitCode "dot" ["-Tpdf", "-o", out] gv
                 case ec of
                   ExitSuccess -> pure ()
                   ExitFailure n -> do
                     putStrLn ("Dot failed with " ++ show n)
                     putStrLn err
