{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE UndecidableSuperClasses #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE InstanceSigs #-}

module Huron.Compile.Types where

import           Control.Applicative (Alternative, empty, (<|>))
import           Control.Category
import           Control.Monad.Cont (runCont, cont)
import           Control.Monad.Fix (MonadFix)
import           Control.Monad.Identity (runIdentity)
import           Control.Monad.Reader (MonadReader, ask)
import           Control.Monad.State (State, runState, state)
import           Control.Monad.Writer (Writer, runWriter, tell, execWriter)

import qualified Data.Functor.Compose as F
import           Data.Functor.Const (Const (..))
import           Data.Functor.Contravariant (Contravariant)
import           Data.Functor.Product (Product(..))
import           Data.Functor.Sum (Sum(..))
import           Data.Kind (Constraint, Type)
import           Data.List (intercalate)
import           Data.Maybe (maybe)
import           Data.Monoid (Ap(..))
import           Data.Proxy (Proxy)
import           Data.String (IsString)
import           Data.Text (Text)
import qualified Data.Text as T
import           Data.Typeable (Typeable, (:~:)(..), eqT)
import           Data.Void (Void)

import           Debug.Trace (traceM)

import           GHC.TypeError

data Atom a b
data Type (a :: Data.Kind.Type)
data Value (a :: Data.Kind.Type)

data Program (dialects :: [DialectKind]) a b where
    AtomP :: Located dialects op -> op (Program dialects) (Atom a b) -> Program dialects a b

data DialectSet dialects where
    NoDialects :: DialectSet '[]
    AddDialect :: forall dialect dialects. Dialect dialect => DialectSet dialects -> DialectSet (dialect ': dialects)
deriving instance Show (DialectSet dialects)

data GenericSet (f :: k -> Data.Kind.Type) (as :: [k]) where
    NoMore :: GenericSet f '[]
    AddToSet :: f a -> GenericSet f as -> GenericSet f (a ': as)

lookupSet :: Located ds d -> GenericSet f ds -> f d
lookupSet Here (AddToSet x _) = x
lookupSet (There i) (AddToSet _ xs) = lookupSet i xs

traverseGenericSet :: Applicative m => (forall a. f a -> m (g a)) -> GenericSet f as -> m (GenericSet g as)
traverseGenericSet _ NoMore = pure NoMore
traverseGenericSet f (AddToSet x as) = AddToSet <$> f x <*>  traverseGenericSet f as

fmapGenericSet :: (forall a. f a -> g a) -> GenericSet f as -> GenericSet g as
fmapGenericSet f = runIdentity Prelude.. traverseGenericSet (pure Prelude.. f)

type DialectLocations locs ds = GenericSet (Located ds) locs

extendDialectLocations :: DialectSet ds' -> DialectLocations locs ds -> DialectLocations locs (ds' ++ ds)
extendDialectLocations ds = fmapGenericSet (moveDialectPtr ds)

findDialectLocation :: KnownLocation (Locate d ds) => GenericSet (Located ds') ds -> Located ds' d
findDialectLocation = lookupSet knownLocation

builtinDialect :: KnownLocation (Locate BuiltinP locs) => DialectLocations locs ds -> Located ds BuiltinP
builtinDialect = findDialectLocation

composeDialect :: KnownLocation (Locate Compose locs) => DialectLocations locs ds -> Located ds Compose
composeDialect = findDialectLocation

strongDialect :: KnownLocation (Locate StrongP locs) => DialectLocations locs ds -> Located ds StrongP
strongDialect = findDialectLocation

cartesianDialect :: KnownLocation (Locate CartesianP locs) => DialectLocations locs ds -> Located ds CartesianP
cartesianDialect = findDialectLocation

arrowDialect :: KnownLocation (Locate ArrowP locs) => DialectLocations locs ds -> Located ds ArrowP
arrowDialect = findDialectLocation

class KnownDialectLocations (ds :: [DialectKind]) (all :: [DialectKind]) where
    requiredDialects :: DialectLocations ds all

instance KnownDialectLocations '[] all where
    requiredDialects = NoMore

instance (KnownLocation (Locate d all), KnownDialectLocations ds all) => KnownDialectLocations (d ': ds) all where
    requiredDialects = AddToSet knownLocation requiredDialects

class KnownLocationSubset (ds :: [DialectKind]) (all :: [DialectKind]) where
    locationSubset :: DialectLocations all all' -> DialectLocations ds all'
instance KnownLocationSubset '[] all where
    locationSubset _ = NoMore
instance (KnownLocation (Locate d all), KnownLocationSubset ds all) => KnownLocationSubset (d ': ds) all where
    locationSubset ds = AddToSet (lookupSet knownLocation ds) (locationSubset ds)

class KnownDialects (ds :: [DialectKind]) where
    knownDialects :: DialectSet ds

instance KnownDialects '[] where
    knownDialects = NoDialects

instance (Dialect x, KnownDialects xs) => KnownDialects (x ': xs) where
    knownDialects = AddDialect @x knownDialects

withDialectsTypeable :: DialectSet xs -> (Typeable xs => a) -> a
withDialectsTypeable NoDialects f = f
withDialectsTypeable (AddDialect xs) f = withDialectsTypeable xs f

withKnownDialects :: DialectSet xs -> (KnownDialects xs => a) -> a
withKnownDialects NoDialects f = f
withKnownDialects (AddDialect xs) f = withKnownDialects xs f

data Types ds ty where
    TypeW :: Located ds d -> d (Program ds) (Huron.Compile.Types.Type ty) -> Types ds ty
data Typed ds ty where
    Typed :: Types (ProgramDialects pgm) ty -> Typed pgm (Value ty)

type family (++) (as :: [k]) (bs :: [k]) :: [k] where
    '[] ++ bs = bs
    (x':xs) ++ bs = x':(xs ++ bs)

data SomeTypedProgram pgm i where
    SomeTypedProgram :: Layout (Typed pgm) a -> pgm i a -> SomeTypedProgram pgm i
data SomeProgramType pgm where
    SomeProgramType :: Types (ProgramDialects pgm) ty -> SomeProgramType pgm
data SomeDialectType dialects dialect where
    SomeDialectType ::(forall pgm. dialect pgm (Huron.Compile.Types.Type a)) -> SomeDialectType dialects dialect
data SomeProgram pgm where
    SomeProgram :: pgm a b -> SomeProgram pgm

type family ProgramDialects (pgm :: Data.Kind.Type -> Data.Kind.Type -> Data.Kind.Type) :: [ DialectKind ]
type instance ProgramDialects (Program dialects) = dialects

data OneAtom pgm d a b where
    OneAtom :: d pgm (Atom a b) -> OneAtom pgm d a b
type instance ProgramDialects (OneAtom pgm d) = ProgramDialects pgm

data AlongsidePgm pgm1 pgm2 a b = AlongsidePgm (pgm1 a b) (pgm2 a b)
type instance ProgramDialects (AlongsidePgm a b) = ProgramDialects a

type instance ProgramDialects (GetProgramStructure pgm pgm' m f) = ProgramDialects pgm

data Attr where
    Attr :: Attribute a => AttrName -> a -> Attr

data SomeAttrVal where
    SomeAttrVal :: Attribute a => a -> SomeAttrVal

data SomeType where
    SomeType :: Dialect dialect => dialect pgm (Huron.Compile.Types.Type x) -> SomeType

data Located (xs :: [k]) (x :: k) where
    Here :: Located (x ': xs) x
    There :: Located xs x -> Located (a ': xs) x

data SomeLocated (xs :: [k]) where
    SomeLocated :: forall x xs. Located xs x -> SomeLocated xs

data Compose pgm x where
    ComposeP :: pgm a b -> pgm b c -> Compose pgm (Atom a c)

data ArrowP pgm x where
    IdP      :: ArrowP pgm (Atom a a)

data CartesianP pgm x where
    BroadcastP :: CartesianP pgm (Atom a (a, a))
    FstP  :: CartesianP pgm (Atom (a, b) a)
    SndP  :: CartesianP pgm (Atom (a, b) b)
    EmptyP :: CartesianP pgm (Atom a ())
deriving instance Show (CartesianP pgm a)

data StrongP pgm x where
    BimapP :: pgm a a' -> pgm b b' -> StrongP pgm (Atom (a, b) (a', b'))

data BuiltinP pgm x where
    UnrealizedConversionCast :: Layout (Typed pgm) b -> BuiltinP pgm (Atom a b)

class KnownLocation (l :: Located xs x) where
    locate :: Located xs x

instance KnownLocation Here where
    locate = Here

instance KnownLocation th => KnownLocation (There th) where
    locate = There (locate @_ @_ @th)

knownLocation :: forall x xs. KnownLocation (Locate x xs) => Located xs x
knownLocation = locate @xs @x @(Locate x xs)

type family Locate' (dialect :: k) (dialects :: [k]) (all :: [k]) :: Located dialects dialect where
    Locate' x (x ': xs) all = Here
    Locate' x (y ': xs) all = There (Locate' x xs all)
    Locate' x '[] all = TypeError (GHC.TypeError.Text "Could not find " :<>: ShowType x :<>: GHC.TypeError.Text " in " :<>: ShowType all)

type Locate dialect dialects = Locate' dialect dialects dialects

matchLocated :: Alternative m => Located xs a -> Located xs b -> m (a :~: b)
matchLocated Here Here = pure Refl
matchLocated (There x) (There y) = (\Refl -> Refl) <$> matchLocated x y
matchLocated _ _ = empty

atom :: forall dialect a b dialects. KnownLocation (Locate dialect dialects) => dialect (Program dialects) (Atom a b) -> Program dialects a b
atom op = AtomP (locate @dialects @dialect @(Locate dialect dialects)) op

ty :: forall dialect ty dialects. KnownLocation (Locate dialect dialects) => (forall pgm. dialect pgm (Huron.Compile.Types.Type ty)) -> Types dialects ty
ty = TypeW (locate @dialects @dialect @(Locate dialect dialects))

mkTy :: forall (d :: DialectKind) ty ds
      . Typeable d
     => DialectSet ds
     -> d (Program ds) (Huron.Compile.Types.Type ty)
     -> Maybe (Types ds ty)
mkTy ds a = do
  l <- findDialect @d ds
  Dict <- pure (getDialectFromSet ds l)
  pure (TypeW l a)

compose :: KnownLocation (Locate Compose dialects) => Program dialects a b -> Program dialects b c -> Program dialects a c
compose f g = atom (ComposeP f g)

idP :: KnownLocation (Locate ArrowP dialects) => Program dialects a a
idP = atom IdP

unrealizedConversionCastP :: KnownLocation (Locate BuiltinP dialects) => Layout (Typed (Program dialects)) b -> Program dialects a b
unrealizedConversionCastP t = atom (UnrealizedConversionCast t)

type HasDialect x xs = KnownLocation (Locate x xs)

instance (HasDialect ArrowP dialects, HasDialect Compose dialects) => Category (Program dialects) where
    (.) = flip compose
    id = idP

type family Satisfies (xs :: [k -> Constraint]) (x :: k) :: Constraint where
    Satisfies '[] x = ()
    Satisfies (cls ': clss) x = (cls x, Satisfies clss x)

newtype OpName = OpName Text deriving newtype (Show, Eq, Ord, IsString)
newtype AttrName = AttrName Text deriving newtype (Show, Eq, Ord, IsString)
newtype TypeName = TypeName Text deriving newtype (Show, Eq, Ord, IsString)
newtype VarName = VarName Text deriving newtype (Show, Eq, Ord, IsString)
newtype DialectName = DialectName Text deriving newtype (Show, Eq, Ord, IsString)

data Formatter
    = Formatter
    { formatterType :: forall ds a. DialectSet ds -> Types ds a-> String
    }

class (Typeable a, Satisfies (AttributeInterfaces a) a) => Attribute a where
    type AttributeInterfaces a :: [ Data.Kind.Type -> Constraint ]

    attrFormat :: Formatter -> a -> String
    attrIfaceWitness :: IfaceWitness (AttributeInterfaces a) a
    default attrIfaceWitness :: KnownIfaceWitness (AttributeInterfaces a) a => IfaceWitness (AttributeInterfaces a) a
    attrIfaceWitness = knownIfaceWitness

newtype IntegerAttr = IntegerAttr Integer

instance Attribute IntegerAttr where
    type AttributeInterfaces IntegerAttr = '[]

    attrFormat _ (IntegerAttr x) = show x

data TypeLayoutAttr ds where
    TypeLayoutAttr :: DialectSet ds -> Layout (Typed (Program ds)) a -> TypeLayoutAttr ds

instance Typeable ds => Attribute (TypeLayoutAttr ds) where
    type AttributeInterfaces (TypeLayoutAttr ds) = '[]

    attrFormat formatter (TypeLayoutAttr ds (x :: Layout (Typed (Program ds)) a)) =
        let l :: Layout (Const ()) a
            (l, tys)    = runWriter (traverseLayout (\(Typed t) -> tell [formatterType formatter ds t] >> pure (Const ())) x)
        in "(" ++ intercalate ", " tys ++ ")"

type DialectKind = (Data.Kind.Type -> Data.Kind.Type -> Data.Kind.Type) -> Data.Kind.Type -> Data.Kind.Type

class (Typeable dialect, Satisfies (DialectInterfaces dialect) dialect ) => Dialect dialect where
    type DialectInterfaces dialect :: [ DialectKind -> Constraint ]

    dialectName :: DialectName

    ifaceWitness :: IfaceWitness (DialectInterfaces dialect) dialect
    default ifaceWitness :: KnownIfaceWitness (DialectInterfaces dialect) dialect => IfaceWitness (DialectInterfaces dialect) dialect
    ifaceWitness = knownIfaceWitness

    typeName :: dialect pgm (Huron.Compile.Types.Type ty) -> TypeName
    typeName = \case {}

    typeDescriptor :: dialect pgm (Huron.Compile.Types.Type ty) -> ty
    typeDescriptor = \case {}

    typeSubtypes :: Applicative m
                 => (forall a. Types (ProgramDialects pgm) a -> m (Types (ProgramDialects pgm') a))
                 -> dialect pgm (Huron.Compile.Types.Type ty) -> m (dialect pgm' (Huron.Compile.Types.Type ty))
    typeSubtypes f d = case d of {}

    matchDialectType :: Alternative m
              => DialectSet (ProgramDialects pgm)
              -> dialect pgm (Huron.Compile.Types.Type ty) -> dialect pgm (Huron.Compile.Types.Type ty')
              -> m (ty :~: ty')
    matchDialectType _ _ _ = empty

    opDescription :: DialectSet (ProgramDialects pgm) -> dialect pgm (Atom a b)
                  -> OpDescription dialect pgm a b

    opPrograms :: Applicative m
               => (forall ty. Types (ProgramDialects pgm) ty -> m (Types (ProgramDialects pgm') ty))
               -> (forall a b. pgm a b -> m (pgm' a b))
               -> dialect pgm (Atom a b) -> m (dialect pgm' (Atom a b))
    opAttributes :: (Contravariant m, Applicative m)
                 => DialectSet (ProgramDialects p)
                 -> (forall ty. Attr -> m Attr)
                 -> dialect p (Atom a b) -> m (dialect p (Atom a b))
    opAttributes _ _ = pure

opNameStr :: Dialect d => DialectSet (ProgramDialects pgm) -> d pgm (Atom (a :: Data.Kind.Type) (b :: Data.Kind.Type)) -> OpName
opNameStr ds d = case opDescription ds d of
                   OpDescription { opName = n } -> n

--    opArgInfo :: (Monad m, Alternative f, KnownDialects dialects) => (forall x. OperandInfo dialects -> f x)
--              -> dialect (Program dialects) (Atom a b) -> InputLayout f b -> m (InputLayout f a)
--    opResInfo :: (Monad m, KnownDialects dialects) => (forall x. OperandInfo dialects -> f x)
--              -> dialect (Program dialects) (Atom a b) -> Layout f a -> m (Layout f b)
class KnownIfaceWitness (cs :: [k -> Constraint]) (x :: k) where
    knownIfaceWitness :: IfaceWitness cs x

instance KnownIfaceWitness '[] x where
    knownIfaceWitness = IfaceEmptyW

instance (c x, Typeable c, KnownIfaceWitness xs x) => KnownIfaceWitness (c ': xs) x where
    knownIfaceWitness = IfaceAddW knownIfaceWitness

data IfaceWitness (cs :: [k -> Constraint]) (x :: k) where
    IfaceEmptyW :: IfaceWitness '[] x
    IfaceAddW   :: (Typeable c, c x) => IfaceWitness xs x -> IfaceWitness (c ': xs) x

data Dict (c :: Constraint) where
    Dict :: c => Dict c

queryInterface :: forall (constraint :: DialectKind -> Constraint) (dialect :: DialectKind) (proxy :: DialectKind -> Data.Kind.Type)
                . (Dialect dialect, Typeable constraint) => proxy dialect -> Maybe (Dict (constraint dialect))
queryInterface _ = go (ifaceWitness @dialect)
  where
    go :: forall xs. IfaceWitness xs dialect -> Maybe (Dict (constraint dialect))
    go (IfaceAddW @c next)
        | Just Refl <- eqT @constraint @c = Just Dict
        | otherwise = go next
    go IfaceEmptyW = Nothing

type family XEmptyL (phase :: Data.Kind.Type) :: Bool
type family XScalarL (phase :: Data.Kind.Type) :: Bool
type family XCombineL (phase :: Data.Kind.Type) :: Bool
type family XL (phase :: Data.Kind.Type) :: (Data.Kind.Type -> Data.Kind.Type) -> Data.Kind.Type -> Data.Kind.Type
--type family XIgnoreL (phase :: Data.Kind.Type) :: Bool

data NormalL
type instance XEmptyL NormalL = 'True
type instance XScalarL NormalL = 'True
type instance XCombineL NormalL = 'True
type instance XL NormalL = F.Compose (Const Void)
--type instance XIgnoreL NormalL = 'False

--type InputL = NormalL
data InputL
type instance XEmptyL InputL = 'True
type instance XScalarL InputL = 'True
type instance XCombineL InputL = 'True
type instance XL InputL = InputX

data InputX f a where
    AnyL :: InputX f a

data Layout' phase f a where
    EmptyL   :: XEmptyL d ~ True => Layout' d f ()
    ScalarL  :: XScalarL d ~ True => f (Value a) -> Layout' d f (Value a)
    CombineL :: XCombineL d ~ True =>  Layout' d f a -> Layout' d f b -> Layout' d f (a, b)
--    IgnoreL  :: XIgnoreL d ~ True => Layout' d f a
    XL       :: XL phase f x -> Layout' phase f x

data SomeLayout' phase f where
    SomeLayout :: Layout' phase f a -> SomeLayout' phase f
type SomeLayout = SomeLayout' NormalL

collectInputs :: Monoid x => (forall a. f a -> x) -> InputLayout f a -> x
collectInputs f (XL AnyL) = mempty
collectInputs f EmptyL = mempty
collectInputs f (CombineL a b) = collectInputs f a <> collectInputs f b
collectInputs f (ScalarL a) = f a

showLayout :: (forall x. f x -> String) -> Layout' p f a -> String
showLayout showScalar (ScalarL x) = "(ScalarL " ++ showScalar x ++ ")"
showLayout showScalar EmptyL = "EmptyL"
--showLayout showScalar IgnoreL = "IgnoreL"
showLayout showScalar (CombineL a b) = "(CombineL " ++ showLayout showScalar a ++ " " ++ showLayout showScalar b ++ ")"
showLayout _ XL {} = "XL" -- TODO

data Both f g a where
    Both :: f a -> g a -> Both f g a

fst1 :: Both f g a -> f a
fst1 (Both x _) = x

snd1 :: Both f g a -> g a
snd1 (Both _ y) = y

{-# INLINE zipLayouts #-}
zipLayouts :: XL p ~ F.Compose (Const Void) => Layout' p f a -> Layout' p g a -> Layout' p (Both f g) a
--zipLayouts IgnoreL _ = IgnoreL
--zipLayouts _ IgnoreL = IgnoreL
zipLayouts EmptyL EmptyL = EmptyL
zipLayouts (ScalarL x) (ScalarL y) = ScalarL (Both x y)
zipLayouts (CombineL a b) (CombineL c d) = CombineL (zipLayouts a c) (zipLayouts b d)

type Layout = Layout' NormalL
type InputLayout = Layout' InputL

instance Monoid f => Alternative (Const f) where
    empty = Const mempty
    Const a <|> Const b = Const (a <> b)

instance (Alternative f, Alternative (XL phase f)) => Semigroup (Layout' phase f a) where
    EmptyL <> EmptyL = EmptyL
    CombineL a b <> CombineL c d = CombineL (a <> c) (b <> d)
    ScalarL x <> ScalarL y = ScalarL (x <|> y)
    XL x <> XL y = XL (x <|> y)

mkInputLayout :: Layout f a -> InputLayout f a
mkInputLayout EmptyL = EmptyL
mkInputLayout (ScalarL x) = ScalarL x
mkInputLayout (CombineL a b) = CombineL (mkInputLayout a) (mkInputLayout b)

{-# INLINE fmapLayout #-}
fmapLayout :: (forall a. f a -> g a) -> Layout' p f a -> Layout' p g a
fmapLayout f x = runIdentity (traverseLayout (pure Prelude.. f) x)

inlLayout :: Layout' p f a -> Layout' p (Sum f f') a
inlLayout = fmapLayout InL

{-# INLINE traverseLayout #-}
traverseLayout :: Applicative m => (forall a. f a -> m (g a)) -> Layout' p f a -> m (Layout' p g a)
traverseLayout _ EmptyL = pure EmptyL
traverseLayout f (ScalarL x) = ScalarL <$> f x
traverseLayout f (CombineL a b) = CombineL <$> traverseLayout f a <*> traverseLayout f b

--foldLayout :: Monoid m => (forall a. f a -> m) -> Layout' p f a -> m
--foldLayout f l = snd $ runState (traverseLayout (\x -> state (\s -> (x, s <> f x))) l) mempty

{-# INLINE foldLayout #-}
foldLayout :: Monoid m => (forall a. f a -> m) -> Layout' p f a -> m
foldLayout _ EmptyL = mempty
foldLayout f (ScalarL x) = f x
foldLayout f (CombineL a b) = foldLayout f a <> foldLayout f b

{-# INLINE traverseLayout_ #-}
traverseLayout_ :: Applicative m => (forall a. f a -> m ()) -> Layout' p f a -> m ()
traverseLayout_ f = getAp Prelude.. foldLayout (Ap Prelude.. f)

data NameKind = Variable | SymbolNameKind deriving Show

data OperandInfo dialects ty where
    OperandInfo :: { opNameTemplate :: VarName
                   , opNameKind     :: NameKind
                   , opType         :: Types dialects ty
                   } -> OperandInfo dialects (Value ty)

type ResultInfo = OperandInfo

operand :: VarName -> Types dialects ty -> OperandInfo dialects (Value ty)
operand nm ty = OperandInfo { opNameTemplate = nm, opType = ty, opNameKind = Variable }

data GetProgramStructure pgm pgm' m f a b
    = GetProgramStructure
    { transfer :: pgm a b -> Layout f a -> m (pgm' a b, Layout f b)
    , initialProgram :: pgm a b
    }


type GetProgramStructure' pgm = GetProgramStructure pgm pgm

data OpDescription (op :: DialectKind) pgm a b where
    OpDescription ::
        { opName :: OpName
        , opInputs :: InputLayout (OperandInfo (ProgramDialects pgm)) a
        -- ^ Describes the inputs into the operation

        , opCalcOutput ::
            forall f f' m pgm'.
            Monad m => Located (ProgramDialects pgm) op -> Layout f a
                    -> (forall a. Types (ProgramDialects pgm) a -> Types (ProgramDialects pgm') a)
                    -> (forall a. ResultInfo (ProgramDialects pgm) a -> m (f a))
                    -> op (GetProgramStructure pgm pgm' m f) (Atom a b)
                    -> m (op pgm' (Atom a b), Layout f b)
        -- ^ Given an input layout and a way to map through programs, return the output layout
        } -> OpDescription op pgm a b

newtype ConstProgram (ds :: [DialectKind]) x a b = ConstProgram x
type instance ProgramDialects (ConstProgram ds x) = ds

newtype AttachDialects (ds :: [DialectKind]) p a b = AttachDialects (p a b)
type instance ProgramDialects (AttachDialects ds p) = ds

class LayoutFromTuple l where
    layoutFromTuple :: Alternative f => Layout f l
instance LayoutFromTuple () where
    layoutFromTuple = EmptyL
instance (LayoutFromTuple a, LayoutFromTuple b) => LayoutFromTuple (a, b) where
    layoutFromTuple = CombineL layoutFromTuple layoutFromTuple
instance LayoutFromTuple (Value x) where
    layoutFromTuple = ScalarL empty

type family MakeLayout f r l where
    MakeLayout f r () = r
    MakeLayout f r (a, b) = MakeLayout f (MakeLayout f r b) a
    MakeLayout f r (Value x) = f (Value x) -> r

makeLayout :: (Layout g l -> r) -> Layout f l -> MakeLayout g r l
makeLayout go EmptyL = go EmptyL
makeLayout go (CombineL a b) = makeLayout (\a' -> makeLayout (\b' -> go (CombineL a' b')) b) a
makeLayout go (ScalarL x) = \x' -> go (ScalarL x')

layout :: forall t f. LayoutFromTuple t => MakeLayout f (Layout f t) t
layout = makeLayout @f Prelude.id (layoutFromTuple @t @Proxy)

mkLayoutFromList :: (XCombineL phs ~ True, XEmptyL phs ~ True) => [SomeLayout' phs f] -> SomeLayout' phs f
mkLayoutFromList [] = SomeLayout EmptyL
mkLayoutFromList (SomeLayout a:as) =
    case mkLayoutFromList as of
      SomeLayout x -> SomeLayout (CombineL a x)

-- * Dialect Instances

type OpLayout dialects = Layout (OperandInfo dialects)

--class Structural (d :: DialectKind) where
--    opStructure ::
--
--class DataFlow (d :: DialectKind) where
--    opTransfer :: Layout f a -> d pgm (Atom a b) -> Layout f b

instance Dialect Compose where
    type DialectInterfaces Compose = '[]

    dialectName = DialectName "compose"

    opDescription _ ComposeP {} =
        OpDescription "compose"
                      (XL AnyL) -- We can accept any type as input
                      (\_ inputLayout _ _ (ComposeP aOutput bOutput) -> do
                         (a', aOutput') <- transfer aOutput (initialProgram aOutput) inputLayout
                         (b', bOutput') <- transfer bOutput (initialProgram bOutput) aOutput'
                         pure (ComposeP a' b', bOutput'))
    opPrograms _ f (ComposeP a b) = ComposeP <$> f a <*> f b

--    opArgInfo opInfo (ComposeP (AtomP (getDialect -> Dict) g) (AtomP (getDialect -> Dict) f)) res  = opArgInfo opInfo f res  >>= opArgInfo opInfo g
--    opResInfo opInfo (ComposeP (AtomP (getDialect -> Dict) g) (AtomP (getDialect -> Dict) f)) args = opResInfo opInfo g args >>= opResInfo opInfo f

instance Dialect ArrowP where
    type DialectInterfaces ArrowP = '[]

    dialectName = DialectName "arrow"
    typeName = error "absurd"
    opDescription _ IdP {} =
        OpDescription "id"
                      (XL AnyL)
                      (\_ input _ _ _ -> pure (IdP, input))

    opPrograms _ _ IdP = pure IdP

--    opArgInfo _ IdP = pure
--    opResInfo _ IdP = pure

instance Dialect CartesianP where
    type DialectInterfaces CartesianP = '[]

    dialectName = DialectName "cartesian"

    opDescription _ BroadcastP =
        OpDescription "broadcast" (XL AnyL)
                      (\_ input _ _ _ -> pure (BroadcastP, CombineL input input))
    opDescription _ FstP =
        OpDescription "fst" (CombineL (XL AnyL) (XL AnyL))
                      (\_ (CombineL l _) _ _ _ -> pure (FstP, l))
    opDescription _ SndP =
        OpDescription "snd" (CombineL (XL AnyL) (XL AnyL))
                      (\_ (CombineL _ l) _ _ _ -> pure (SndP, l))
    opDescription _ EmptyP =
        OpDescription "empty" (XL AnyL)
                      (\_ _ _ _ _ -> pure (EmptyP, EmptyL))


    opPrograms _ _ BroadcastP = pure BroadcastP
    opPrograms _ _ FstP = pure FstP
    opPrograms _ _ SndP = pure SndP
    opPrograms _ _ EmptyP = pure EmptyP

--    opArgInfo _ BroadcastP (CombineL a b) = pure (fmapLayout (\(Both a b) -> a <|> b) (zipLayouts a b))
--    opArgInfo _ (FstP {}) x = error "fstp sndp" --pure (CombineL x IgnoreL)
--    opArgInfo _ (SndP {}) x = error "fstp sndp" --pure (CombineL IgnoreL x)
--
--    opResInfo _ BroadcastP a = pure (CombineL a a)
--    opResInfo _ FstP (CombineL a b) = pure a
--    opResInfo _ SndP (CombineL a b) = pure b

broadcastP :: KnownLocation (Locate CartesianP dialects) => Program dialects a (a, a)
broadcastP = atom BroadcastP

fstP :: KnownLocation (Locate CartesianP dialects) => Program dialects (a, b) a
fstP = atom FstP

sndP :: KnownLocation (Locate CartesianP dialects) => Program dialects (a, b) b
sndP = atom SndP

instance Dialect StrongP where
    type DialectInterfaces StrongP = '[]

    dialectName = DialectName "strong"

    opDescription ds (BimapP a b) =
        OpDescription "bimap" (CombineL (XL AnyL) (XL AnyL))
                      (\_ (CombineL a b) _ _ (BimapP fa fb) -> do
                         (a', al) <- transfer fa (initialProgram fa) a
                         (b', bl) <- transfer fb (initialProgram fb) b
                         pure (BimapP a' b', CombineL al bl))

    opPrograms fTy f (BimapP a b) = BimapP <$> f a <*> f b


bimapP :: KnownLocation (Locate StrongP dialects)
       => Program dialects a b -> Program dialects c d -> Program dialects (a, c) (b, d)
bimapP a b = atom (BimapP a b)

splitP :: (KnownLocation (Locate StrongP dialects), KnownLocation (Locate CartesianP dialects), KnownLocation (Locate Compose dialects))
       => Program dialects a b -> Program dialects a c -> Program dialects a (b, c)
splitP a b = broadcastP `compose` bimapP a b

instance Dialect BuiltinP where
    type DialectInterfaces BuiltinP = '[]

    dialectName = DialectName "builtin"

    opDescription ds (UnrealizedConversionCast l) =
        OpDescription "unrealized_conversion_cast" (XL AnyL)
                      (\_ _ reType mkResult op@(UnrealizedConversionCast l) -> do
                         l' <- traverseLayout (\(Typed t@(TypeW {})) -> mkResult OperandInfo { opNameTemplate = "res", opType = t, opNameKind = Variable }) l
                         pure (UnrealizedConversionCast (fmapLayout (\(Typed t) -> Typed (reType t)) l), l'))

    opPrograms fTy _ (UnrealizedConversionCast l) = UnrealizedConversionCast <$> traverseLayout (\(Typed t) -> Typed <$> fTy t) l

getDialect :: forall dialect dialects
            . KnownDialects dialects => Located dialects dialect -> Dict (Dialect dialect)
getDialect = getDialectFromSet (knownDialects @dialects)

isDialect :: forall d' d proxy. (Typeable d', Typeable d) => proxy d -> Maybe (d :~: d')
isDialect _ = eqT @d @d'

findDialect :: forall dialect dialects. Typeable dialect => DialectSet dialects -> Maybe (Located dialects dialect)
findDialect NoDialects = Nothing
findDialect (AddDialect @dialect' xs)
    | Just Refl <- eqT @dialect @dialect' = Just Here
    | otherwise =
        case findDialect xs of
          Nothing -> Nothing
          Just x -> Just (There x)

getDialectFromSet :: forall dialect dialects. DialectSet dialects -> Located dialects dialect -> Dict (Dialect dialect)
getDialectFromSet (AddDialect _) Here = Dict
getDialectFromSet (AddDialect x) (There l) = getDialectFromSet x l

liftTypeProgram :: Types ds a -> Types ds a
liftTypeProgram = Prelude.id

propagateInput :: GenericProgram pgm
               => DialectSet (ProgramDialects pgm) -> Layout (Const ()) a -> pgm a b -> Layout (Const ()) b
propagateInput ds input (viewAtom -> AtomG d@(getDialectFromSet ds -> Dict) x) =
  case opDescription ds x of
    OpDescription { opCalcOutput = get } ->
      snd $
      runIdentity (get d input Prelude.id (\_ -> pure (Const ()))
                       (fmapProgram Prelude.id
                        (\p -> GetProgramStructure { initialProgram = p
                                                   , transfer = \p l -> pure (p, propagateInput ds l p) }) x))

programType :: GenericProgram pgm
            => DialectSet (ProgramDialects pgm)
            -> Layout (Typed (Program (ProgramDialects pgm))) a
            -> pgm a b
            -> Layout (Typed (Program (ProgramDialects pgm))) b
programType ds input =
  programOutputSkeleton ds input (\OperandInfo { opType = t } -> Typed t)

programOutputSkeletonM
    :: (GenericProgram pgm, Monad m)
    => DialectSet (ProgramDialects pgm)
    -> Layout f a
    -> (forall a. ResultInfo (ProgramDialects pgm) a -> m (f a))
    -> pgm a b -> m (Layout f b)
programOutputSkeletonM ds input mkResult (viewAtom -> AtomG d@(getDialectFromSet ds -> Dict) a) =
  case opDescription ds a of
    OpDescription { opCalcOutput = get } ->
      snd <$> get d input Prelude.id mkResult (fmapProgram Prelude.id (\p -> GetProgramStructure (\x l -> (,) x <$> programOutputSkeletonM ds l mkResult x) p) a)

programOutputSkeleton
    :: GenericProgram pgm
    => DialectSet (ProgramDialects pgm)
    -> Layout f a -> (forall a. ResultInfo (ProgramDialects pgm) a -> f a)
    -> pgm a b -> Layout f b
programOutputSkeleton ds input mkResult =
    runIdentity Prelude.. programOutputSkeletonM ds input (pure Prelude.. mkResult)

class HasDialectSet r where
    type DialectSetFor r :: [DialectKind]
    dialectSet :: r -> DialectSet (DialectSetFor r)

matchType :: forall ds a b m
           . (Alternative m, Monad m)
          => DialectSet ds -> Types ds a -> Types ds b -> m (a :~: b)
matchType ds (TypeW al a) (TypeW bl b) = do
  Refl <- matchLocated al bl
  case getDialectFromSet ds al of
    Dict -> matchDialectType ds a b

viewType :: forall (d :: DialectKind) pgm ty ds
          . (Typeable d, ProgramDialects pgm ~ ds)
         => DialectSet ds
         -> Types ds ty
         -> Maybe (d pgm (Huron.Compile.Types.Type ty))
viewType ds (TypeW l ty) =
  case getDialectFromSet ds l of
    Dict @(Dialect d') -> do
      Refl <- eqT @d @d'
      pure (fmapType Prelude.id ty)

-- * Utilities

fmapProgram :: Dialect d => (forall ty. Types (ProgramDialects pgm) ty -> Types (ProgramDialects pgm') ty) -> (forall a b. pgm a b -> pgm' a b) -> d pgm (Atom a b) -> d pgm' (Atom a b)
fmapProgram fTy f x = runIdentity (opPrograms (pure Prelude.. fTy) (pure Prelude.. f) x)

foldProgram :: (Dialect d, Monoid m) => (forall a b. pgm a b -> m) -> d pgm (Atom a b) -> m
foldProgram f = execWriter Prelude.. opPrograms pure (\p -> tell (f p) >> pure p)

fmapType :: Dialect d => (forall ty. Types (ProgramDialects pgm) ty -> Types (ProgramDialects pgm') ty)
         -> d pgm (Huron.Compile.Types.Type a) -> d pgm' (Huron.Compile.Types.Type a)
fmapType f x = runIdentity (typeSubtypes (pure Prelude.. f) x)


dialects :: forall dialects a b. Program dialects a b -> Program dialects a b
dialects = Prelude.id

isInR :: Sum f g x -> Bool
isInR InR {} = True
isInR _ = False

oneSum :: Sum f f x -> f x
oneSum (InL x) = x
oneSum (InR x) = x

tyFromDialects :: forall (d :: DialectKind) ds pgm a. Typeable d => DialectSet ds -> (forall pgm. d pgm (Huron.Compile.Types.Type a)) -> Types ds a
tyFromDialects ds d =
    case findDialect @d ds of
      Nothing -> error "Could not find dialect"
      Just l -> TypeW l d

addDialectSets :: DialectSet as -> DialectSet bs -> DialectSet (as ++ bs)
addDialectSets NoDialects bs = bs
addDialectSets (AddDialect @dialect xs) bs =
    AddDialect @dialect (addDialectSets xs bs)

moveDialectPtr :: DialectSet new -> Located ds d -> Located (new ++ ds) d
moveDialectPtr NoDialects x = x
moveDialectPtr (AddDialect xs) x = There (moveDialectPtr xs x)

-- * Rewrite

cataProgramM :: (Monad m, GenericProgram p)
             => DialectSet (ProgramDialects p)
             -> (forall ty. Types (ProgramDialects p) ty -> m (Types (ProgramDialects rewritten) ty))
             -> (forall a b d. p a b -> Located (ProgramDialects p) d -> d rewritten (Atom a b) -> m (rewritten a b))
             -> p a b -> m (rewritten a b)
cataProgramM ds fTy fProg p@(viewAtom -> AtomG l d) =
  case getDialectFromSet ds l of
    Dict -> do
      d' <- opPrograms fTy (cataProgramM ds fTy fProg) d
      fProg p l d'

cataProgram :: GenericProgram p
            => DialectSet (ProgramDialects p)
            -> (forall ty. Types (ProgramDialects p) ty -> Types (ProgramDialects rewritten) ty)
            -> (forall a b d. p a b -> Located (ProgramDialects p) d -> d rewritten (Atom a b) -> rewritten a b)
            -> p a b -> rewritten a b
cataProgram ds ty prog = runIdentity Prelude.. cataProgramM ds (pure Prelude.. ty) (\p l d -> pure (prog p l d))

cataProgramWithLayoutM
  :: (Monad m, GenericProgram p, ProgramDialects p ~ ProgramDialects p')
  => Layout f a -> DialectSet (ProgramDialects p)
  -> (forall a. ResultInfo (ProgramDialects p) a -> m (f a))
  -> (forall a b d. p a b -> Layout f a -> Located (ProgramDialects p) d -> d p' (Atom a b) -> m (p' a b))
  -> p a b -> m (p' a b, Layout f b)
cataProgramWithLayoutM input ds mkResult atom prog@(viewAtom -> AtomG l d) =
  case getDialectFromSet ds l of
    Dict ->
      case opDescription ds d  of
        OpDescription { opCalcOutput = calcOutput } -> do
          (d', b') <- calcOutput l input Prelude.id mkResult (fmapProgram Prelude.id (\p -> GetProgramStructure { initialProgram = p, transfer = \p l -> cataProgramWithLayoutM l ds mkResult atom p }) d)
          d'' <- atom prog input l d'
          pure (d'', b')

cataProgramWithLayout
  :: (GenericProgram p, ProgramDialects p ~ ProgramDialects p')
  => Layout f a -> DialectSet (ProgramDialects p)
  -> (forall a. ResultInfo (ProgramDialects p) a -> f a)
  -> (forall a b d. p a b -> Layout f a -> Located (ProgramDialects p) d -> d p' (Atom a b) -> p' a b)
  -> p a b -> (p' a b, Layout f b)
cataProgramWithLayout input ds mkResult atom p =
  runIdentity (cataProgramWithLayoutM input ds (pure Prelude.. mkResult) (\p i l d -> pure (atom p i l d)) p)

popDialect :: DialectSet (d ': ds) -> Program (d ': ds) a b -> Program ds a b
popDialect ds@(AddDialect ds') = cataProgram ds (popTypeDialect ds') (\_ l d -> case l of { Here -> error "popDialect: head present"; There l' -> AtomP l' d })

popTypeDialect :: DialectSet ds -> Types (d ': ds) a -> Types ds a
popTypeDialect ds (TypeW Here _) = error "popTypeDialect: head present"
popTypeDialect ds (TypeW (There l) t) = case getDialectFromSet ds l of
                                          Dict -> TypeW l (fmapType (popTypeDialect ds) t)

matchLayouts :: Alternative m
             => DialectSet (ProgramDialects p) -> Layout (Typed p) a -> Layout (Typed p) b
             -> m (a :~: b)
matchLayouts ds (ScalarL (Typed x)) (ScalarL (Typed y)) =
  (\Refl -> Refl) <$> maybe empty pure (matchType ds x y)
matchLayouts ds (CombineL a b) (CombineL c d) =
  (\Refl Refl -> Refl) <$> matchLayouts ds a c
                       <*> matchLayouts ds b d
matchLayouts _ EmptyL EmptyL = pure Refl
matchLayouts _ _ _ = empty

pushDialectLayout :: forall d ds a. DialectSet ds -> Layout (Typed (Program ds)) a -> Layout (Typed (Program (d ': ds))) a
pushDialectLayout ds = fmapLayout (\(Typed t) -> Typed (push t))
  where
    push :: forall a. Types ds a -> Types (d ': ds) a
    push (TypeW l a)
      | Dict <- getDialectFromSet ds l = TypeW (There l) (fmapType push a)

moveType :: DialectSet ds' -> DialectSet ds -> Types ds a -> Types (ds' ++ ds) a
moveType x y (TypeW l a) | Dict <- getDialectFromSet y l = TypeW (moveDialectPtr x l) (fmapType (moveType x y) a) --(moveDialectPtr x l) a

translateTypeLayout :: ProgramDialects p ~ ProgramDialects p' => Layout (Typed p) a -> Layout (Typed p') a
translateTypeLayout = fmapLayout (\(Typed (TypeW l t)) -> Typed (TypeW l t))

-- Realize casts

class GenericProgram pgm where
    viewAtom :: pgm a b -> AtomG pgm a b
    setAtom :: AtomG pgm a b -> pgm a b -> pgm a b

-- class ConstructibleProgram pgm where


data AtomG pgm a b where
    AtomG :: Located (ProgramDialects pgm) d -> d pgm (Atom a b) -> AtomG pgm a b

instance GenericProgram (Program ds) where
    viewAtom (AtomP l d) = AtomG l d
    setAtom (AtomG l d) _ = AtomP l d

-- Simple annotatoins
data AnnotatedProgram ann pgm a b where
     AnnotateProgram :: ann a b -> pgm a b -> AnnotatedProgram ann pgm a b
type instance ProgramDialects (AnnotatedProgram ann pgm) = ProgramDialects pgm

dumpType :: forall ds a. DialectSet ds -> Types ds a -> String
dumpType ds (TypeW (d@(getDialectFromSet ds -> Dict) :: Located ds d) t) =
  let DialectName dn = dialectName @d
      TypeName tn = typeName t
  in "!" ++ T.unpack dn ++ "." ++ T.unpack tn

dumpProgram :: GenericProgram p => DialectSet (ProgramDialects p) -> p a b -> String
dumpProgram ds = dumpProgram' ds (\_ -> "")

dumpProgram' :: GenericProgram p => DialectSet (ProgramDialects p) -> (forall a b. p a b -> String) -> p a b -> String
dumpProgram' ds f x@(viewAtom -> AtomG (getDialectFromSet ds -> Dict) p) =
  case opDescription ds p of
    OpDescription { opName = OpName nm } ->
      let parens | null regions = Prelude.id
                 | otherwise    = \x -> "(" <> x <> ")"

          (_, regions) = runWriter $
                         opPrograms pure
                                    (\p -> tell (" " <> dumpProgram' ds f p) >> pure p)
                                    p
      in parens (T.unpack nm ++ f x ++ regions)

-- Datum locs

data DatumLoc lay a where
    DatumHere :: DatumLoc a a
    DatumFst  :: DatumLoc a x -> DatumLoc (a, b) x
    DatumSnd  :: DatumLoc b x -> DatumLoc (a, b) x

deriving instance Show (DatumLoc lay a)

modifyAtDatum :: DatumLoc x a -> Layout f x -> (f a -> f a) -> Layout f x
modifyAtDatum loc l f = runIdentity (datum loc (pure Prelude.. f) l)
--modifyAtDatum DatumHere (ScalarL x) f = ScalarL (f x)
--modifyAtDatum (DatumFst xs) (CombineL a b) f = CombineL (modifyAtDatum xs a f) b
--modifyAtDatum (DatumSnd xs) (CombineL a b) f = CombineL a (modifyAtDatum xs b f)
--modifyAtDatum _ EmptyL _ = EmptyL

datum :: Functor m => DatumLoc x a -> (f a -> m (f a)) -> Layout f x -> m (Layout f x)
datum DatumHere f (ScalarL x) = ScalarL <$> f x
datum (DatumFst xs) f (CombineL a b) = (\a' -> CombineL a' b) <$> datum xs f a
datum (DatumSnd xs) f (CombineL a b) = CombineL a <$> datum xs f b

getDatum :: DatumLoc x a -> Layout f x -> f a
getDatum loc = getConst Prelude.. datum loc Const
--getDatum DatumHere (ScalarL x) = 
--getDatum (DatumFst xs) (CombineL a _) = getDatum xs a
--getDatum (DatumSnd xs) (CombineL _ b) = getDatum xs b

mkInputMap :: Layout f a -> Layout (DatumLoc a) a
mkInputMap EmptyL = EmptyL
mkInputMap (ScalarL _) = ScalarL DatumHere
mkInputMap (CombineL a b) = CombineL (fmapLayout DatumFst (mkInputMap a)) (fmapLayout DatumSnd (mkInputMap b))
