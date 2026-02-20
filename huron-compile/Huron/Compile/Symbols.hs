-- | Support for operations that contain regions with custom names

module Huron.Compile.Symbols where

import           Huron.Compile.Types

import           Control.Monad.Identity (runIdentity)
import           Control.Monad.State (put, get, runState)
import           Control.Monad.Writer (tell, runWriter)

import qualified Data.Kind as Hs
import           Data.Text (Text)
import qualified Data.Text as T

data Symbols (a :: Hs.Type)

newtype SymbolName = SymbolName Text deriving (Show, Eq)

data SymbolTable pgm symbols input x where
    Symbol :: SymbolName -> pgm symbols input x -> SymbolTable pgm symbols input x
    NoSymbols :: SymbolTable pgm symbols input ()
    CombineSymbolTable :: SymbolTable pgm symbols input x
                       -> SymbolTable pgm symbols input y
                       -> SymbolTable pgm symbols input (x, y)

symbols :: Applicative m
        => (forall b. pgm symbols input b -> m (pgm' symbols' input' b))
        -> SymbolTable pgm symbols input x -> m (SymbolTable pgm' symbols' input' x )
symbols map (Symbol nm pgm) = Symbol nm <$> map pgm
symbols map (CombineSymbolTable a b) = CombineSymbolTable <$> symbols map a <*> symbols map b
symbols map NoSymbols = pure NoSymbols

foldSymbols :: Monoid m
            => (forall b. pgm symbols input b -> m) -> SymbolTable pgm symbols input x -> m
foldSymbols f = snd . runWriter . symbols (\x -> tell (f x) >> pure x)

foldSymbols1 :: Semigroup m
             => m -> (forall b. pgm symbols input b -> m) -> SymbolTable pgm symbols input x -> m
foldSymbols1 e f = snd . flip runState e . symbols (\x -> get >>= \o -> put (o <> f x) >> pure x)

foldrSymbols :: (forall b. pgm symbols input b -> m -> m) -> m -> SymbolTable pgm symbols input x -> m
foldrSymbols f i = snd . flip runState i . symbols (\x -> get >>= \o -> put (f x o) >> pure x)

fmapSymbols :: (forall b. pgm symbols input b -> pgm' symbols' input b)
            -> SymbolTable pgm symbols input x -> SymbolTable pgm' symbols' input x
fmapSymbols f = runIdentity . symbols (pure . f)

symbolsToLayoutA :: forall f x m pgm symbols input. Applicative m
                 => (forall a. SymbolName -> pgm symbols input a -> m (Layout f a))
                 -> SymbolTable pgm symbols input x -> m (Layout f x)
symbolsToLayoutA mkLayout (Symbol nm pgm) = mkLayout nm pgm
symbolsToLayoutA mkLayout NoSymbols = pure EmptyL
symbolsToLayoutA mkLayout (CombineSymbolTable a b) = CombineL <$> symbolsToLayoutA mkLayout a <*> symbolsToLayoutA mkLayout b

-- class SymbolTable dialect where
--     -- | Given an operation containing symbols, traverse the entire operation
--     opSymbols :: Applicative m
--               => (forall a b. SymbolName -> pgm a b -> m (SomeProgram pgm))
--               -> dialect pgm (Atom a b) -> m (dialect pgm (Atom a b))

data SymbolSig a where
    SymbolSig :: SymbolName -> SymbolSig a
    NoSymbolSig :: SymbolSig ()
    CombineSymbolSig :: SymbolSig a -> SymbolSig b -> SymbolSig (a, b)

class HasSymbolTable (dialect :: DialectKind) where
    getSymbols :: dialect pgm (Type (Symbols a)) -> SymbolSig a

data SomeSymbolTable pgm i where
    SomeSymbolTable :: SymbolTable pgm a i a -> SomeSymbolTable pgm i
data SomeSymbolSig where
    SomeSymbolSig :: SymbolSig a -> SomeSymbolSig

data HideSymbolTableOutput pgm circle i where
    HideSymbolTableOutput :: SymbolTable pgm circle i a -> HideSymbolTableOutput pgm circle i
data SomeIncompleteSymbolTable pgm i where
    SomeIncompleteSymbolTable :: (forall circle. HideSymbolTableOutput pgm circle i) -> SomeIncompleteSymbolTable pgm i
data SymbolTableBuilder pgm circle i where
    SymbolTableBuilder :: SymbolTable pgm circle i a -> SymbolTableBuilder pgm circle i

symbolTableSignature :: SymbolTable pgm symbols i a -> SymbolSig a
symbolTableSignature (Symbol nm _) = SymbolSig nm
symbolTableSignature NoSymbols = NoSymbolSig
symbolTableSignature (CombineSymbolTable a b) = CombineSymbolSig (symbolTableSignature a) (symbolTableSignature b)

data FoundSymbol def symbols input x pgm where
    FoundSymbol :: pgm x ty -> def symbols input ty -> FoundSymbol def symbols input x pgm

findSymbol :: (forall a b c. pgm a b -> pgm b c -> pgm a c)
           -> (forall a b. pgm (a, b) a) -> (forall a b. pgm (a, b) b) -> (forall a. pgm a a)
           -> SymbolName
           -> SymbolTable def symbols input x
           -> Maybe (FoundSymbol def symbols input x pgm)
findSymbol mkCompose mkFst mkSnd mkId nm (Symbol nm' def)
  | nm == nm' = Just (FoundSymbol mkId def)
findSymbol mkCompose mkFst mkSnd mkId nm (CombineSymbolTable a b)
  | Just (FoundSymbol get def) <- findSymbol mkCompose mkFst mkSnd mkId nm a =
      Just (FoundSymbol (mkFst `mkCompose` get) def)
  | Just (FoundSymbol get def) <- findSymbol mkCompose mkFst mkSnd mkId nm b =
      Just (FoundSymbol (mkSnd `mkCompose` get) def)
findSymbol _ _ _ _ _ _ = Nothing

--completeSymbolTable :: forall pgm i a. SomeIncompleteSymbolTable pgm i -> SymbolTable pgm a i a
--completeSymbolTable (SomeIncompleteSymbolTable mkHidden) =
--   case mkHidden @() of
--     HideSymbolTableOutput (symTbl :: SymbolTable pgm () i circle) ->
--       case mkHidden @circle of
--         HideSymbolTableOutput symTbl' ->
--           matchSymbolStructure ' x  symTbl'

newtype SymbolNameAttr = SymbolNameAttr SymbolName

instance Attribute SymbolNameAttr where
    type AttributeInterfaces SymbolNameAttr = '[]

    attrFormat _ (SymbolNameAttr (SymbolName nm)) = "@" ++ T.unpack nm
