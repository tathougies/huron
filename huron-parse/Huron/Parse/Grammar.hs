{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE UndecidableInstances #-}
module Huron.Parse.Grammar where

import           Huron.Compile.Analysis
import           Huron.Compile.Builtin
import           Huron.Compile.Graphviz
import           Huron.Compile.Symbols
import           Huron.Compile.Types
import           Huron.Compile.Usage
import           Huron.Parse.Lex
import           Huron.Parse.Types

import           Control.Applicative (Applicative, Alternative, Const(..), (<|>), optional, empty)
import           Control.Monad (MonadPlus)
import           Control.Monad.Fix (MonadFix, mfix)
import           Control.Monad.Identity (Identity(..), runIdentity)
import           Control.Monad.Reader (MonadReader, ReaderT, runReaderT, ask)
import           Control.Monad.State (MonadState, StateT, State, runState, runStateT, get, put)
import           Control.Monad.Trans (MonadTrans(lift))

import qualified Data.ByteString as B
import qualified Data.Kind as K (Type)
import           Data.Maybe (maybe)
import           Data.Proxy (Proxy(..))
import           Data.Text (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import           Data.Typeable (Typeable, (:~:)(Refl), eqT)

import qualified Debug.Trace as Trace

trace :: String -> a -> a
trace _ = id
-- trace = Trace.trace

traceM :: Monad m => String -> m ()
traceM _ = pure ()
-- traceM = Trace.traceM

type ParseDialects ds = ( KnownLocation (Locate StrongP ds), KnownLocation (Locate CartesianP ds)
                        , KnownLocation (Locate ArrowP ds), KnownLocation (Locate Compose ds)
                        , KnownLocation (Locate BuiltinP ds)
                        )

type NameLayout ds = Layout (NamedAndTyped ds)

--data NamedL
--type instance XEmptyL NamedL = 'True
--type instance XScalarL NamedL = 'True
--type instance XCombineL NamedL = 'True
--type instance XL NamedL = NamedX
--
--data NamedX f a where
--    NoName :: NamedX f a

data ParsedOp dialects dialect i where
    ParsedOp :: Program dialects i o -> dialect (Program dialects) (Atom (o :: K.Type) (x :: K.Type)) -> ParsedOp dialects dialect i

class (Monad p, MonadFail p, Alternative p, MonadPlus p, MonadFix p) => HuronLexer p where
  curToken :: p (Maybe Token)
  advanceToken :: p ()
  token :: String -> p ()

instance HuronLexer m => HuronLexer (StateT s m) where
    curToken = lift curToken
    advanceToken = lift advanceToken
    token = lift . token
instance HuronLexer m => HuronLexer (ReaderT s m) where
    curToken = lift curToken
    advanceToken = lift advanceToken
    token = lift . token

data SomeOperand pgm i where
    SomeOperand ::  Types (ProgramDialects pgm) ty -> pgm i (Value ty) -> SomeOperand pgm i

class (MonadFail p, HuronLexer p, MonadFix p) => HuronParser p ds d i | p -> ds d i where
  operandP :: p (SomeOperand (Program ds) i)
  typeP :: p (SomeProgramType (Program ds))

  operationP :: p (SomeParsedOp ds i)

  withDialects :: DialectSet ds' -> (forall p'. HuronParser p' (ds' ++ ds) d i => p' a) -> p a
  withInputs :: NameLayout ds i' -> (forall p'. HuronParser p' ds d i' => p' a) -> p a

  thisOpName :: p Text
  thisDialect :: p (Located ds d)
  allDialects :: p (DialectSet ds)
  allNames :: p (NameLayout ds i)

  resetDialect :: Located ds d' -> Text -> (forall p'. HuronParser p' ds d' i => p' a) -> p a

  parseDialects :: p (RequiredParseDialects ds)

thisTypeName :: HuronParser p ds d i => p Text
thisTypeName = thisOpName

data HuronParse ds where
  HuronParse :: DialectSet ds
             -> Located ds d
             -> HuronParse ds

data HuronParseOp d ds i where
  HuronParseOp :: Text -> DialectSet ds -> Located ds d -> NameLayout ds i
               -> RequiredParseDialects ds
               -> HuronParseOp d ds i

addDialects :: DialectSet ds' -> RequiredParseDialects ds -> RequiredParseDialects (ds' ++ ds)
addDialects = extendDialectLocations

type RequiredParseDialects ds = DialectLocations '[Compose, BuiltinP, StrongP, CartesianP, ArrowP] ds

parseHuron :: (HuronLexer l, ParseDialects ds)
           => DialectSet ds
           -> Located ds d
           -> l (SomeTypedProgram (Program ds) ())
parseHuron ds defaultDialect = do

  let parseProgram :: forall b a ds d p i
                    . HuronParser p ds d i
                   => NameLayout ds b -> Program ds a b
                   -> p (NamedAndTypedProgram ds a)
      parseProgram aLayout program = do
        ps <- parseDialects
        mOp <- parseOp [] aLayout
        case mOp of
          Nothing -> pure (NamedAndTypedProgram aLayout program)
          Just (SomeParsedOp output intoAtom dialect atom) -> do
            let frag = AtomP (strongDialect ps) (BimapP atomP (AtomP (arrowDialect ps) IdP))
                program' = AtomP (composeDialect ps) (ComposeP program (AtomP (composeDialect ps) (ComposeP (AtomP (cartesianDialect ps) BroadcastP) frag)))
                atomP = AtomP (composeDialect ps) (ComposeP intoAtom (AtomP dialect atom))

            parseProgram (CombineL output aLayout) program'

  NamedAndTypedProgram l b <- runReaderT (runP (parseProgram EmptyL idP)) (HuronParseOp mempty ds defaultDialect EmptyL requiredDialects)
  pure (SomeTypedProgram (fmapLayout (\case { NamedAndTyped _ t -> Typed t; NoName t -> Typed t; }) l) b)

parseWithByteString :: (Monad m, MonadFix m) => B.ByteString -> L m a -> m a
parseWithByteString bs (L go) = do
  (x, _) <- runStateT go (Left (newLexState bs))
  pure x

type HuronLex = Either LexState (Maybe Token, LexState)
newtype L alt a = L { runL :: StateT HuronLex alt a } deriving newtype (Monad, Alternative, Functor, Applicative, MonadPlus, MonadFail, MonadFix)
newtype P ds d i lex a = P { runP :: ReaderT (HuronParseOp d ds i) lex a } deriving newtype (Monad, Alternative, Functor, Applicative, MonadTrans, HuronLexer, MonadFail, MonadPlus, MonadFix)

instance (MonadFail alt, MonadPlus alt, MonadFix alt) => HuronLexer (L alt) where
  curToken = L $ do
               x <- get
               case x of
                 Right (cur, _) -> pure cur
                 Left ls ->
                   trace ("CUr token : " ++ show (lsRemaining ls)) $
                   case continueLex ls of
                     Nothing -> put (Right (Nothing, ls)) >> pure Nothing
                     Just (ERROR _ _ msg, _) -> fail ("Lex error: " ++ msg)
                     Just (tok, ls') -> put (Right (Just tok, ls')) >> pure (Just tok)

  advanceToken = L $ do
                   x <- get
                   case x of
                     Right (_, ls') -> put (Left ls')
                     Left ls -> case continueLex ls of
                                  Nothing -> put (Right (Nothing, ls))
                                  Just (_, ls') -> put (Left ls')

  token t = L $ do
              x <- get
              let ls'' = case x of
                           Right (_, ls') -> consumeToken ls'
                           Left ls -> consumeToken ls

              case ls'' of
                -- Token not parsed
                Nothing -> fail "Could not parse token"
                Just ls''' -> trace ("Consumed token " ++ show t ++ ", remaining is " ++ show (lsRemaining ls''')) $ put (Left ls''')
    where
      tokenText = T.pack t
      tokenBs = TE.encodeUtf8 tokenText
      lastChar = case B.unsnoc tokenBs of
                   Nothing -> error "Token must not be empty"
                   Just (_, c) -> c

      consumeToken ls = do
        ls' <- skipWhitespace ls
        rem <- B.stripPrefix tokenBs (lsRemaining ls')
        let ls'' = ls { lsPos = lsPos ls + B.length tokenBs
                      , lsRemaining = rem
                      , lsPrevChar = lastChar }
        pure ls''

findVariableInLayout :: (KnownLocation (Locate CartesianP locs), KnownLocation (Locate Compose locs), KnownLocation (Locate ArrowP locs))
                     => DialectLocations locs ds -> Text -> NameLayout ds b -> Maybe (SomeOperand (Program ds) b)
findVariableInLayout _ nm EmptyL = Nothing
findVariableInLayout _ _ (ScalarL NoName {}) = Nothing
findVariableInLayout pds nm (ScalarL (NamedAndTyped nm' ty))
    | Identifier nm == nm' = Just (SomeOperand ty (AtomP (arrowDialect pds) IdP))
    | otherwise = Nothing
findVariableInLayout parseDialects nm (CombineL a b) =
    case findVariableInLayout parseDialects nm a of
      Nothing ->
          case findVariableInLayout parseDialects nm b of
            Nothing -> Nothing
            Just (SomeOperand ty f) -> Just (SomeOperand ty (AtomP (composeDialect parseDialects) (ComposeP (AtomP (cartesianDialect parseDialects) SndP) f)))
      Just (SomeOperand ty f) -> Just (SomeOperand ty (AtomP (composeDialect parseDialects) (ComposeP (AtomP (cartesianDialect parseDialects) FstP) f)))

parens, braces :: HuronParser p ds d i => p a -> p a
braces = delimited OBRACE CBRACE
parens = delimited OPAREN CPAREN

delimited :: HuronParser p ds d i => Token -> Token -> p a -> p a
delimited obrace cbrace go = do
  trace "expect obrace" (expectToken obrace)
  x <- trace "Going to do inside brace" go
  trace "Look for cbrace" (expectToken cbrace)
  pure x

instance HuronLexer lex => HuronParser (P ds d i lex) ds d i where
    thisOpName = P $ do
                   HuronParseOp n _ _ _ _ <- ask
                   pure n
    thisDialect = P $ do
                    HuronParseOp _ _ d _ _ <- ask
                    pure d
    allDialects = P $ do
                    HuronParseOp _ ds _ _ _ <- ask
                    pure ds
    allNames = P $ do
                 HuronParseOp _ _ _ l _ <- ask
                 pure l
    parseDialects = P $ do
                      HuronParseOp _ _ _ _ ds <- ask
                      pure ds
    resetDialect d' nm' go =
        P $ do
          HuronParseOp _ ds _ l parseDialects <- ask
          runReaderT (runP go) (HuronParseOp nm' ds d' l parseDialects )

    typeP = defaultTypeP
    operandP = P $ do
      t <- lift curToken
      case t of
        Just (VARIABLE v) -> do
          HuronParseOp _ _ _ nms parseDialects <- ask
          case findVariableInLayout parseDialects v nms of
            Nothing -> fail "Could not find variable"
            Just x -> pure x
        _ -> fail "Expected operand"

    withDialects dialects' f = P $ do
      HuronParseOp nm (dialects :: DialectSet ds) d input parseDialects <- ask
      let input' = fmapLayout (\case { NamedAndTyped nm (TypeW l w) ->
                                           case getDialectFromSet dialects l of
                                             Dict -> NamedAndTyped nm (TypeW (moveDialectPtr dialects' l) (fmapType (moveType dialects' dialects) w))
                                     ; NoName (TypeW l w) -> case getDialectFromSet dialects l of
                                                               Dict -> NoName (TypeW (moveDialectPtr dialects' l) (fmapType (moveType dialects'  dialects) w))
                                     }) input

      runReaderT (runP f) (HuronParseOp nm (addDialectSets dialects' dialects) (moveDialectPtr dialects' d) input' (addDialects dialects' parseDialects))

    withInputs lay f = P $ do
      HuronParseOp nm dialects d _ parseDialects <- ask
      runReaderT (runP f) (HuronParseOp nm dialects d lay parseDialects)

    operationP = do
      HuronParseOp _ _ _ input _ <- P ask
      mOp <- parseOp [] input
      case mOp of
        Nothing -> fail "Expected operation"
        Just op -> pure op

defaultTypeP :: forall p ds d i. HuronParser p ds d i => p (SomeProgramType (Program ds))
defaultTypeP = do
  expectToken TYPE
  dialectOrType <- name
  c <- curToken
  ds <- allDialects
  (SomeLocated @dialect dialect, tyName) <-
    case c of
      Just DOT -> do
        advanceToken
        case findDialectByName dialectOrType ds of
          Nothing -> fail "Could not find dialect"
          Just d -> (,) d <$> name
      _   -> do
        d <- thisDialect
        pure (SomeLocated d, dialectOrType)
  Dict :: Dict (Dialect dialect) <- pure (getDialectFromSet ds dialect)
  case queryInterface @ConcreteSyntax @dialect (Proxy @dialect) of
    Nothing -> fail "Could not parse type in dialect"
    Just Dict -> do
      SomeDialectType t <- resetDialect dialect tyName (withKnownDialects ds (concreteTypeSyntax @dialect))
      let ty = TypeW dialect t
      pure (SomeProgramType ty)

data NamedAndTypedProgram ds a where
  NamedAndTypedProgram :: NameLayout ds b -> Program ds a b -> NamedAndTypedProgram ds a

data NamedAndTyped pgm a where
    NamedAndTyped :: Identifier -> Types pgm ty -> NamedAndTyped pgm (Value ty)
    NoName :: Types pgm ty -> NamedAndTyped pgm (Value ty)

class ConcreteSyntax dialect where
    concreteSyntax :: (HuronParser p dialects dialect i, KnownDialects dialects)
                   => p (ParsedOp dialects dialect i)
    concreteTypeSyntax :: (HuronParser p dialects dialect i, KnownDialects dialects)
                       => p (SomeDialectType dialects dialect)
    concreteTypeSyntax = fail "no types"

getDefaultDialect :: MonadState (HuronParse ds) m => m (SomeLocated ds)
getDefaultDialect = do
  HuronParse _ d <- get
  pure (SomeLocated d)

resolveDialect :: HuronParser p ds d i => Text -> p (SomeLocated ds)
resolveDialect nm = do
  ds <- allDialects
  case findDialectByName nm ds of
    Nothing -> fail "Unknown dialect"
    Just d -> pure d

findDialectByName :: Text -> DialectSet ds -> Maybe (SomeLocated ds)
findDialectByName _ NoDialects = Nothing
findDialectByName nm (AddDialect @dialect ds) =
  if DialectName nm == dialectName @dialect
  then pure (SomeLocated Here)
  else
    case findDialectByName nm ds of
      Nothing -> Nothing
      Just (SomeLocated x) -> pure (SomeLocated (There x))

name :: HuronLexer l => l Text
name = do
  c <- curToken
  case c of
    Just (NAME i) -> advanceToken >> pure i
    _ -> fail "Expected identifier"

comma :: HuronLexer l => l ()
comma = do
  c <- curToken
  case c of
    Just COMMA -> advanceToken
    _ -> trace "Comma not found" (fail "Expected comma")

sepBy :: HuronLexer l => l () -> l a -> l [a]
sepBy delim a = go
  where
    go = (a >>= \a' -> next (a':)) <|> pure []

    next as = oneMore as <|> trace "Finish list" (pure (as []))
    oneMore as = do
      delim
      x <- a
      next ((x:).as)

sepBy1 :: HuronLexer l => l () -> l a -> l [a]
sepBy1 delim a = do
  x <- a
  xs <- (delim *> sepBy delim a) <|> pure []
  pure (x:xs)

sepByMatched :: HuronLexer l => [b] -> l () -> l a -> l [(a, b)]
sepByMatched [] _ _ = pure []
sepByMatched [b] _ pa = do
  a <- pa
  pure [(a, b)]
sepByMatched (b:bs) delim pa = do
  a <- pa
  delim
  abs <- sepByMatched bs delim pa
  pure ((a, b):abs)

layoutP :: HuronParser p ds d i => p [SomeProgramType (Program ds)]
layoutP = singleType <|> multiType
  where
    singleType = pure <$> typeP
    multiType = parens (sepBy comma typeP)

expectToken :: HuronLexer l => Token -> l ()
expectToken t = do
  c <- curToken
  if trace (" GOt " ++ show c) c == Just t then advanceToken else fail "expectToken"

opP :: HuronParser m ds d i => String -> m a -> m a
opP op f = do
  i <- thisOpName
  if T.unpack i == op then f else fail "Wrong op"

data SomeParsedOp ds a where
    SomeParsedOp :: NameLayout ds b
                 -> Program ds a opInput
                 -> Located ds d
                 -> d (Program ds) (Atom opInput b)
                 -> SomeParsedOp ds a

regionP :: forall ds d p i
         . HuronParser p ds d i
        => p (SomeTypedProgram (Program ds) i)
regionP = do
  input <- allNames
  pds <- parseDialects
  go EmptyL (AtomP (cartesianDialect pds) EmptyP) input (AtomP (arrowDialect pds) IdP)
  where
    go :: forall input output r
        . Layout (Typed (Program ds)) r -> Program ds output r
        -> NameLayout ds output -> Program ds i output -> p (SomeTypedProgram (Program ds) i)
    go retLayout ret rLayout pgm = do
      pds <- parseDialects
      mOp <- optional (withInputs rLayout operationP)
      case mOp of
        Nothing -> pure (SomeTypedProgram retLayout (AtomP (composeDialect pds) (ComposeP pgm ret)))
        Just (SomeParsedOp output mkInput d atom) -> do
          go (typesOnly output) (AtomP (cartesianDialect pds) SndP)
             (CombineL rLayout output) -- TODO ensure not overlap
             (composeNext pds pgm (AtomP (composeDialect pds) $ ComposeP mkInput (AtomP d atom)))

composeNext :: RequiredParseDialects ds -> Program ds a b -> Program ds b c -> Program ds a (b, c)
composeNext pds pgm atom =
    AtomP (composeDialect pds) $ ComposeP pgm $
    AtomP (composeDialect pds) $ ComposeP (AtomP (cartesianDialect pds) BroadcastP) $
    AtomP (strongDialect pds) $ BimapP (AtomP (arrowDialect pds) IdP) $ atom

data Terminator d pgm r where
    Terminator :: (forall (a :: K.Type) (b :: K.Type). d pgm (Atom a b) -> Maybe (b :~: r))
               -> (forall m i o. MonadFail m => Layout (Typed pgm) i -> m (pgm i r))
               -> Terminator d pgm r

regionWithTerminatorP :: forall termDialect final ds d p i
                       . HuronParser p ds d i
                      => Located ds termDialect -> Terminator termDialect (Program ds) final
                      -> p (Program ds i final)
regionWithTerminatorP termDialect (Terminator isRightTerminator tryMkTerminator) = do
  input <- allNames
  pds   <- parseDialects
  Dict  <- getDialectFromSet <$> allDialects <*> pure termDialect
  go input (AtomP (arrowDialect pds) IdP)
  where
    go :: forall input output
        . Typeable termDialect
       => NameLayout ds output -> Program ds i output -> p (Program ds i final)
    go rLayout pgm = do
      pds <- parseDialects
      ds <- allDialects
      mOp <- optional (withInputs rLayout operationP)
      case mOp of
        Nothing -> do
          case tryMkTerminator (typesOnly rLayout) of
            Nothing -> fail "No terminator"
            Just atom ->
              pure (AtomP (composeDialect pds) (ComposeP pgm atom))
        -- No terminator
        Just (SomeParsedOp output mkInput (d@(getDialectFromSet ds -> Dict) :: Located ds atomDialect) atom)
          | Just Refl <- eqT @atomDialect @termDialect, Just Refl <- isRightTerminator atom -> do
              let pgm' = AtomP (composeDialect pds) (ComposeP pgm atom')
                  atom' = AtomP (composeDialect pds) (ComposeP mkInput (AtomP d atom))
              pure pgm'
          | otherwise -> go (CombineL rLayout output) (composeNext pds pgm (AtomP (composeDialect pds)(ComposeP mkInput (AtomP d atom))))

parseOp :: forall a ds d p i
         . HuronParser p ds d i
        => [Text] -> NameLayout ds a -> p (Maybe (SomeParsedOp ds a))
parseOp outputs aLayout = do
  c <- curToken
  case c of
    Just (NAME i) | [] <- outputs -> advanceToken >> (Just <$> parseOpName outputs i)
    Just (VARIABLE v) -> do
      advanceToken
      c <- curToken
      case c of
        Just COMMA -> advanceToken >> parseOp (outputs ++ [v]) aLayout
        Just EQUAL -> do
          advanceToken
          i <- name
          Just <$> parseOpName (outputs ++ [v]) i
        _ -> fail "Expected comma or equal after names"
    Nothing -> pure Nothing
    _ -> fail "expected name or variable"

 where
    parseOpName :: [Text] -> Text -> p (SomeParsedOp ds a)
    parseOpName outputs dialectOrOp = do
      ds <- allDialects
      c <-  curToken
      isDotted <- (== Just DOT) <$> pure c
      (SomeLocated @dialect dialect, op) <-
        if isDotted
        then do
          advanceToken
          (,) <$> resolveDialect dialectOrOp <*> name
        else do
          defaultDialect <- thisDialect
          pure (SomeLocated defaultDialect, dialectOrOp)

      Dict <- pure (getDialectFromSet ds dialect)
      -- Look up the operation in the dialect
      case queryInterface @ConcreteSyntax (Proxy @dialect) of
        Nothing -> fail "Cannot parse ops in dialect"
        Just Dict -> do
          requiredDialects <- parseDialects
          ParsedOp intoAtom atom <- withKnownDialects ds $
                                    runReaderT (runP concreteSyntax) (HuronParseOp op ds dialect aLayout requiredDialects)
          pure (SomeParsedOp (nameAndTypeOutputs ds outputs aLayout (AtomP (composeDialect requiredDialects) (ComposeP intoAtom (AtomP dialect atom))))
                             intoAtom dialect atom)

nameAndTypeOutputs :: forall ds a b
                    . DialectSet ds -> [Text] -> NameLayout ds a -> Program ds a b -> NameLayout ds b
nameAndTypeOutputs ds nms aLay p = res
    where
      (res, remaining) = runState (go aLay p) nms

      go :: forall a b. NameLayout ds a -> Program ds a b
         -> State [Text] (NameLayout ds b)
      go lay (AtomP d@(getDialectFromSet ds -> Dict) a) =
          case opDescription ds a of
            OpDescription { opCalcOutput = get } ->
              fmap snd $
                get d lay id
                    (\OperandInfo { opType = t } ->
                         NamedAndTyped <$> getNextName <*> pure t) $
              fmapProgram (\_ -> error "Don't look")
                          (\p -> GetProgramStructure (\x l -> (,) x <$> go l x) p) a


      getNextName :: State [Text] Identifier
      getNextName = do
        xs <- get
        case xs of
          [] -> error "Not enough named outputs"
          x:xs' -> do
            put xs'
            pure (Identifier x)

-- parsers

numberP :: HuronLexer lex => lex Rational
numberP = do
  c <- curToken
  case c of
    Just (NUMBER l) -> pure l
    _ -> fail "Expected number"

varP :: HuronLexer lex => lex VarName
varP = do
  c <- curToken
  case c of
    Just (VARIABLE t) -> pure (VarName t)
    _ -> fail "Expected variable"

resolvedVarP :: HuronParser p ds d i => p (SomeOperand (Program ds) i)
resolvedVarP = do
  VarName nm <- varP
  names <- allNames
  ds <- parseDialects
  maybe (fail ("Could not find variable " ++ show nm)) (trace "FOund variable" . pure) (findVariableInLayout ds nm names)

symbolNameP :: HuronLexer lex => lex SymbolName
symbolNameP = do
  c <- curToken
  case c of
    Just (SYMBOL x) -> advanceToken >> pure (SymbolName x)
    _ -> fail "Expected symbol"

commaListP :: HuronParser p ds d i => p a -> p [a]
commaListP = sepBy comma

-- * Symbols

class HasSymbol (dialect :: DialectKind) where
    symbolName :: dialect pgm (Atom a b) -> Maybe SymbolName
    symbolType :: DialectSet ds
               -> Layout (Typed (Program ds)) a
               -> dialect (Program ds) (Atom a b)
               -> Maybe (SomeLayout (Typed (Program ds)))

data UnresolvedTable

data ResolveSymbolP pgm x where
    ResolveSymbol :: Layout (Typed pgm) x -> SymbolName -> ResolveSymbolP pgm (Atom a x)
    SymbolTableT :: ResolveSymbolP pgm (Type UnresolvedTable)

instance Dialect ResolveSymbolP where
    type DialectInterfaces ResolveSymbolP = '[]

    dialectName = DialectName "_resolveSymbol"
    opDescription _ (ResolveSymbol ty sym) =
        OpDescription "resolve_symbol"
                      (XL AnyL)
                      (\_ inputLayout retype mkResult _ -> do
                         output <- traverseLayout (\(Typed t) -> mkResult OperandInfo { opNameTemplate = "res", opType = t, opNameKind = Variable}) ty
--                         output <- ScalarL <$> mkResult OperandInfo { opNameTemplate = "symbol", opType = ty }
                         pure (ResolveSymbol (fmapLayout (\(Typed t) -> Typed (retype t)) ty) sym, output))

    typeName SymbolTableT = "symbol_table"
    matchDialectType _ SymbolTableT SymbolTableT = pure Refl
    matchDialectType _ _ _ = empty

data TypedSymbol pgm symbols a b where
    TypedSymbol :: Layout (Typed pgm) x -> pgm (a, symbols) b -> TypedSymbol pgm symbols a x

-- | Read a symboltable
--
-- A symbol table consists of operations which implement the 'HasSymbol' interface.
--
-- This allows us to retrieve a symbol from the operation.
readSymbolTable :: forall p ds d i
                 . HuronParser p ds d i
                => p (SomeSymbolTable (TypedSymbol (Program ds)) i)
readSymbolTable = go
  where
    go = do
      traceM ("readSymbolTable")
      pds <- addDialects newDialects <$> parseDialects
      HideSymbolTableOutput unresolvedTbl <- completeSymbolTable <$> parseOps' (SymbolTableBuilder NoSymbols)
      ds <- allDialects
      i <- allNames
      let knotTied = tieKnot (typesOnly i) ds pds unresolvedTbl

      -- Knot tied has the right type... (finally!), but inside, it still contains unrealized casts, now we have to propagate those
--          knotTied' = realizeCasts knotTied
          knotTied' = knotTied

      pure (SomeSymbolTable (fmapSymbols (\(TypedSymbol ty e) -> TypedSymbol (fmapLayout (\(Typed t) -> Typed (resolveType ds t)) ty)
                                                                             (popDialect (AddDialect @ResolveSymbolP ds) e)) knotTied'))
--                             popDialect (AddDialect @ResolveSymbolP ds) . fst $
--                             (cataProgramWithLayout inputTy (AddDialect @ResolveSymbolP ds) mkDialectType resolveSymbols


    completeSymbolTable :: SymbolTableBuilder (TypedSymbol (Program (ResolveSymbolP ': ds))) (Value UnresolvedTable) i
                        -> HideSymbolTableOutput (TypedSymbol (Program (ResolveSymbolP ': ds))) (Value UnresolvedTable) i
    completeSymbolTable (SymbolTableBuilder xs) = HideSymbolTableOutput xs

    tieKnot :: Layout (Typed (Program ds)) i
            -> DialectSet ds -> RequiredParseDialects (ResolveSymbolP ': ds)
            -> SymbolTable (TypedSymbol (Program (ResolveSymbolP ': ds))) (Value UnresolvedTable) i a
            -> SymbolTable (TypedSymbol (Program (ResolveSymbolP ': ds))) a i a
    tieKnot i ds pds tbl =
      fmapSymbols (\(TypedSymbol sty e) ->
                       let (e', _) = cataProgramWithLayout (CombineL (pushDialectLayout ds i) tblLayout) ds' (\OperandInfo { opType = t} -> Typed t) (\_ -> resolveSymbols ds pds tbl) e
                           ds' = AddDialect @ResolveSymbolP ds
                           tblLayout = ScalarL (Typed (TypeW Here SymbolTableT))
                           e'' = AtomP (composeDialect pds)
                                   (ComposeP (AtomP (strongDialect pds)
                                                    (BimapP (AtomP (arrowDialect pds) IdP)
                                                            (AtomP (builtinDialect pds) (UnrealizedConversionCast (ScalarL (Typed (ty SymbolTableT))))))) e')

                           l = CombineL (pushDialectLayout ds i)
                                        (runIdentity (symbolsToLayoutA (\(SymbolName nm) (TypedSymbol l _) -> pure l) tbl))
                           e''' = resolveCasts ds' (locationSubset pds) l e''
                           e'''' = eliminateUnused' ds' (locationSubset pds) l e'''

                           usage = usageAnalysis ds' l (startAnalysis ds' e''')
                       in -- trace ("Got one symbol\n" ++ dumpProgram' ds' (\p -> let DataFlowAnalysis i o = getTopAnalysis p
                          --                                                      in "[" ++ showLayout (\(Const u) -> show u) i ++ " -> " ++ showLayout (\(Const u) -> show u) o ++ "]") usage ++ "\n" ++
                          --        renderAsDot' nodeAnn (AddDialect ds) (CombineL (fmapLayout (\_ -> Const "x") i) (runIdentity (symbolsToLayoutA (\(SymbolName nm) (TypedSymbol l _) ->
                          --                                                                                                                                                  pure $ fmapLayout (\_ -> Const (T.unpack nm)) l) tbl))) usage) $
                          TypedSymbol sty e'''') tbl

    nodeAnn = NodeAnnotation { extraNodeAnnotation = \(getTopAnalysis -> DataFlowAnalysis _ o) ->
                                                     case getJoin (foldLayout (\(Const u) -> Join u) o) of
                                                       Used -> ",color=red"
                                                       Unused -> ",color=blue"
                             , extraClusterAnnotation = \(getTopAnalysis -> DataFlowAnalysis _ o) ->
                                                        case getJoin (foldLayout (\(Const u) -> Join u) o) of
                                                          Used -> "\ncolor=red;\n"
                                                          Unused -> "\ncolor=blue;\n"
                             }

    extractSymbolLayout :: forall x symbols ds. SymbolTable (TypedSymbol (Program ds)) symbols i x -> Layout (NamedAndTyped ds) x
    extractSymbolLayout NoSymbols = EmptyL
    extractSymbolLayout (Symbol nm (TypedSymbol ty _)) = fmapLayout (\(Typed t) -> NoName t) ty
    extractSymbolLayout (CombineSymbolTable a b) = CombineL (extractSymbolLayout a) (extractSymbolLayout b)

    resolveType :: forall a. DialectSet ds -> Types (ResolveSymbolP ': ds) a -> Types ds a
    resolveType _ (TypeW Here _) = error "Should not happen"
    resolveType ds (TypeW (There xs) x) =
        case getDialectFromSet ds xs of
          Dict -> TypeW xs (fmapType (resolveType ds) x)

    resolveSymbols :: forall a d b circle circle'
                    . DialectSet ds -> RequiredParseDialects (ResolveSymbolP ': ds)
                   -> SymbolTable (TypedSymbol (Program (ResolveSymbolP ': ds))) circle' i circle
                   -> Layout (Typed (Program (ResolveSymbolP ': ds))) a
                   -> Located (ResolveSymbolP ': ds) d
                   -> d (Program (ResolveSymbolP ': ds)) (Atom a b)
                   -> Program (ResolveSymbolP ': ds) a b
    resolveSymbols ds pds tbl l Here (ResolveSymbol ty nm) = do
      case findByType @UnresolvedTable pds (\case { TypeW Here SymbolTableT -> Just Refl; _ -> Nothing}) l of
        Nothing -> error "Could not find symbol table"
        Just e  ->
          case findSymbol (\a b -> AtomP (composeDialect pds) (ComposeP a b))
                          (AtomP (cartesianDialect pds) FstP)
                          (AtomP (cartesianDialect pds) SndP)
                          (AtomP (arrowDialect pds) IdP) nm tbl of
            Nothing -> error "Could not resolve symbol"
            Just (FoundSymbol getSymbol (TypedSymbol symTy p))
              | Just Refl <- matchLayouts (AddDialect @ResolveSymbolP ds) symTy ty ->
                AtomP (composeDialect pds)
                      (ComposeP
                       (AtomP (composeDialect pds)
                        (ComposeP e
                         (AtomP (builtinDialect pds) (UnrealizedConversionCast (typesOnly (extractSymbolLayout tbl))))))
                       getSymbol)
              | otherwise -> error "Found symbol but couldn't match types"
    resolveSymbols _ _ _ _ l d = AtomP l d

    newDialects :: DialectSet '[ResolveSymbolP]
    newDialects = AddDialect @ResolveSymbolP NoDialects

    parseOps' :: SymbolTableBuilder (TypedSymbol (Program (ResolveSymbolP ': ds))) (Value UnresolvedTable) i
              -> p (SymbolTableBuilder (TypedSymbol (Program (ResolveSymbolP ': ds))) (Value UnresolvedTable) i)
    parseOps' xs@(SymbolTableBuilder xs') = do
      traceM "parseOps'"
      inputs <- allNames
      mOp <- withDialects newDialects $ do
               inputs <- allNames
               withInputs (CombineL inputs (ScalarL (NoName (TypeW Here SymbolTableT)))) $
                 (Just <$> ((,) <$> operationP <*> allNames)) <|> pure Nothing
      case mOp of
        Nothing -> traceM "Return none" >> pure (trace "Return none" xs)
        Just (SomeParsedOp outputType mkInput (dialect :: Located ds' d') atom, CombineL inputs' _) -> do
          ds <- allDialects
          let opInputTy = programType ds' inputTy mkInput
              inputTy = CombineL (pushDialectLayout ds (typesOnly inputs)) (ScalarL (Typed (ty SymbolTableT)))
              ds' = AddDialect @ResolveSymbolP ds
          Dict <- case dialect of
                    There dialect' -> pure (getDialectFromSet ds dialect')
                    Here -> pure Dict
          case queryInterface @HasSymbol (Proxy @d') of
            Just Dict | Just nm <- symbolName atom, Just (SomeLayout symTy) <- symbolType ds' opInputTy atom -> do
              pds <- trace ("Got symbol " ++ show nm) (addDialects newDialects <$> parseDialects)
              let mkDialectType :: forall a ds. OperandInfo ds a -> Typed (Program ds) a
                  mkDialectType OperandInfo { opType = t } = Typed t

                  resolved = AtomP (composeDialect pds) (ComposeP mkInput (AtomP dialect atom))

              parseOps' (SymbolTableBuilder $ CombineSymbolTable xs' $ Symbol nm $ TypedSymbol symTy resolved)
            _ -> traceM "No symbol" >> fail "Symbol table operations must have a symbol associated with them"

typesOnly :: NameLayout ds a -> Layout (Typed (Program ds)) a
typesOnly = fmapLayout (\case { NamedAndTyped _ t -> Typed t; NoName t -> Typed t })

findByType :: forall a b ds i
            . RequiredParseDialects ds
           -> (forall b. Types ds b -> Maybe (a :~: b))
           -> Layout (Typed (Program ds)) i
           -> Maybe (Program ds i (Value a))
findByType pds matchTy (ScalarL (Typed x))
  | Just Refl <- matchTy x = Just (AtomP (arrowDialect pds) IdP)
findByType pds matchTy (CombineL a b) =
  case findByType pds matchTy a of
    Just p -> Just (AtomP (composeDialect pds)
                          (ComposeP (AtomP (cartesianDialect pds) FstP)
                                    p))
    Nothing ->
      case findByType pds matchTy b of
        Just p -> Just (AtomP (composeDialect pds)
                              (ComposeP (AtomP (cartesianDialect pds) SndP)
                                        p))
        Nothing -> Nothing
findByType _ _ _ = Nothing
