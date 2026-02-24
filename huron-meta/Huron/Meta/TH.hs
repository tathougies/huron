module Huron.Meta.TH ( importDialect, module Huron.Meta.HsGen ) where

import           Huron.Meta.Check
import           Huron.Meta.Grammar
import           Huron.Meta.HsGen

import           Control.Monad.IO.Class (liftIO)

import qualified Data.ByteString as B
import           Data.List (intercalate)
import           Data.Monoid (Ap(..))

import           System.FilePath (takeDirectory, (</>))
import           Text.Megaparsec (errorBundlePretty)

import           Language.Haskell.TH
import           Language.Haskell.TH.Syntax (addDependentFile)

importDialect :: FilePath -> [ResolvedDialect -> Q [Dec]] -> Q [Dec]
importDialect fp fs = do
  loc <- location
  let fp' = takeDirectory (loc_filename loc) </> fp
  addDependentFile fp'
  b <- liftIO (B.readFile fp')
  case parseDialect b of
    Left (Left e) -> fail ("Lex error: " ++ show e)
    Left (Right e) -> fail ("Parse error:\n" ++ show e)
    Right ds ->
      case checkDialect ds of
        Left es -> fail ("Check errors:\n" ++ intercalate "\n" (map show es))
        Right rd -> getAp (foldMap (\f -> Ap (f rd)) fs)
