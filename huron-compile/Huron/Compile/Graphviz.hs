module Huron.Compile.Graphviz where

import           Huron.Compile.Types

import           Control.Monad (when, unless)
import           Control.Monad.State (State, runState, runStateT, get, put, lift, modify)
import           Control.Monad.Writer (WriterT, runWriterT, runWriter, tell)

import           Data.Foldable (foldMap)
import qualified Data.Functor.Compose as Functor
import           Data.Functor.Const (Const(..))
import qualified Data.Functor.Sum as Functor
import qualified Data.Map.Strict as M
import           Data.Monoid (Any(..), Sum(..))
import           Data.String (fromString)
import qualified Data.Text as T
import           Data.Typeable ((:~:)(..))

newtype NodeName = NodeName String deriving Show
data Port = Port { portLabel :: String
                 , portName :: String }

mkPortTable :: (String -> String -> String) -> [Port] -> String
mkPortTable td [] = ""
mkPortTable td xs = "<TR>" <> foldMap (\p -> td (portName p) (portLabel p)) xs <> "</TR>"

type GB = WriterT String (State Int)

newtype MkConnections = MkConnections (String -> String) deriving newtype (Semigroup, Monoid)

recordInputs :: forall ds a. Bool -> InputLayout (OperandInfo ds) a -> Layout (Const String) a -> ([Port], MkConnections, Layout (Const String) a)
recordInputs includeAll i x = (ports, connections, l)
  where
    ((l, (ports, connections)), _) = runState (runWriterT (go i x)) (mempty, 0)

    include :: forall a. Layout (Const String) a -> WriterT ([Port], MkConnections) (State (M.Map VarName Int, Int)) (Layout (Const String) a)
    include = traverseLayout (\(Const nm) -> record (fromString nm) nm >>= \port ->pure (Const (portName port)))

    go :: forall a. InputLayout (OperandInfo ds) a -> Layout (Const String) a -> WriterT ([Port], MkConnections) (State (M.Map VarName Int, Int)) (Layout (Const String) a)
    go (XL AnyL) l
        | includeAll = include l
        | otherwise = pure l
    go EmptyL EmptyL = pure EmptyL
    go (CombineL a b) (CombineL c d) = CombineL <$> go a c <*> go b d
    go (ScalarL OperandInfo { opNameTemplate = nm }) (ScalarL (Const inPortName)) = do
      port <- record nm inPortName
      pure (ScalarL (Const (portName port)))

    record nm@(VarName nmTxt) inPortName = do
      (m, n) <- get
      let (m', i) = case M.lookup nm m of
                      Nothing -> (M.insert nm 1 m, 0)
                      Just  i -> (M.insert nm (i + 1) m, i)

          nm' | i == 0 = T.unpack nmTxt
              | otherwise = T.unpack nmTxt <> show i

          port = Port { portLabel = nm'
                      , portName = "port" ++ show n }

      put (m', n + 1)

      tell ([port], MkConnections (\nodeName -> inPortName <> "->" <> nodeName <> ":" <> portName port <> ";\n"))
      pure port

collectOutputPorts :: forall ds a x. Layout (Functor.Sum a (Const (Int, Port))) x -> [Port]
collectOutputPorts = foldLayout (\case { Functor.InL {} -> mempty; Functor.InR (Const (_, p)) -> [p] })

data NodeAnnotation p
  = NodeAnnotation
  { extraNodeAnnotation :: forall a b. p a b -> String
  , extraClusterAnnotation :: forall a b. p a b -> String
  }

renderAsDot :: forall p a b
             . GenericProgram p
            => DialectSet (ProgramDialects p)
            -> Layout (Const String) a
            -> p a b
            -> String
renderAsDot = renderAsDot' NodeAnnotation { extraNodeAnnotation = \_ -> ""
                                          , extraClusterAnnotation = \_ -> ""
                                          }

renderAsDot' :: forall p a b
              . GenericProgram p
             => NodeAnnotation p
             -> DialectSet (ProgramDialects p)
             -> Layout (Const String) a
             -> p a b
             -> String
renderAsDot' ann ds l p = "digraph \"expression\" {\n" <>  res <> "}\n"
  where
    ((_, res), _) = runState (runWriterT (go p=<< mkInputs)) 0

    newNodeNum = do
      i <- get
      put (i + 1)
      pure ("n" ++ show i)

    newNode :: forall a. String -> GB (Const String a)
    newNode contents = do
      i <- newNodeNum
      tell $ mconcat [i, "[shape=diamond,label=<", contents, ">];\n"]
      pure (Const i)

    mkInputs = traverseLayout (\(Const txt) -> newNode txt) l

    tdColspan 1 p t = td p t
    tdColspan n "" t = "<TD " <> tdAttrs <> " COLSPAN=\"" <> show n <> "\">" <> t <> "</TD>"
    tdColspan n p t = "<TD " <> tdAttrs <> " COLSPAN=\"" <> show n <> "\" PORT=\"" <> p <> "\">" <> t <> "</TD>"

    td "" t = "<TD " <> tdAttrs <> ">" <> t <> "</TD>"
    td p t = "<TD " <> tdAttrs <> " PORT=\"" <> p <> "\">" <> t <> "</TD>"

    tblAttrs = "BORDER=\"1\" CELLBORDER=\"0\" CELLSPACING=\"0\" CELLPADDING=\"4\""
    tdAttrs = "BORDER=\"1\""

    go :: forall a b. p a b -> Layout (Const String) a -> GB (Bool, String, Layout (Functor.Sum (Const String) (Const (Int, Port))) b)
    go p@(viewAtom -> AtomG d@(getDialectFromSet ds -> Dict) x) input =
      case opDescription ds x of
        OpDescription { opCalcOutput = getOutput, opInputs = inputDecl, opName = OpName nm } -> do
            -- Collect all inputs. If this operation takes inputs, then print it out

            i <- newNodeNum

            rec
              let (inputNames, MkConnections connections, input')
                      | Just Refl <- isDialect @BuiltinP d = recordInputs True inputDecl input
                      | otherwise = recordInputs False inputDecl input
                  mkQualifiedOutputLayout :: forall x. String -> [Port] -> Layout (Functor.Sum (Const String) (Const (Int, Port))) x -> Layout (Const String) x
                  mkQualifiedOutputLayout inputName unemitted =
                      fmapLayout (\case { Functor.InL x -> x
                                        ; Functor.InR (Const (_, p)) ->
                                            let nodeName | any (\u -> portName p == portName u) unemitted = inputName
                                                         | otherwise = outputNode
                                            in Const (nodeName <> ":" <> portName p) })
                  inputNode | regionCount > 0 = i <> "_input"
                            | otherwise = i
                  outputNode | regionCount > 0 = i <> "_output"
                             | otherwise = i
                  outputPorts = collectOutputPorts output
                  showRegionSubgraphs = regionCount > 0 || needsRegionBraces
                  nonEmpty = regionCount > 0 || not (null outputPorts) || hasOps

              (x', regionCount) <-
                  flip runStateT 0 $
                  opPrograms pure (\pgm -> get >>= \rNum -> put (rNum + 1) >>
                                           pure GetProgramStructure { initialProgram = pgm
                                                                    , transfer = \pgm lay -> do
                                                                                   let regionName = i <> "_region" <> show rNum
                                                                                   lift . tell $ if showRegionSubgraphs then "subgraph " <> regionName <> " {\n" else ""
                                                                                   let producedInputPorts = collectOutputPorts lay
                                                                                       -- Produced input ports is all the ports we are taking in produced by the op.

                                                                                       -- Get all ports that were produced locally, but are not part of the output
                                                                                       unemittedPorts = filter (\input -> all (\out -> portName out /= portName input) outputPorts) producedInputPorts

                                                                                   modify (\(m, i, rb, ops) -> (m, i, rb || not (null unemittedPorts), ops))

                                                                                   lift . tell $
                                                                                     case unemittedPorts of
                                                                                       [] -> ""
                                                                                       ps -> i <> "_inputs[shape=none,label=<<TABLE " <> tblAttrs <> "><TR><TD>inputs</TD></TR>" <> mkPortTable td unemittedPorts <> "</TABLE>>];\n"

                                                                                   (hasOps, outName, lay') <- lift $ go pgm (mkQualifiedOutputLayout (i <> "_inputs") unemittedPorts lay)
                                                                                   lift $ tell (if showRegionSubgraphs then "}\n" else "")

                                                                                   let lay'' = fmapLayout (\case { Functor.InL x -> Functor.InL x
                                                                                                                 ; Functor.InR (Const (_, p)) ->
                                                                                                                     Functor.InL (Const (outName <> ":" <> portName p)) }) lay'

                                                                                   modify (\(m, i, rb, ops) -> (m, i, rb, ops || hasOps))

                                                                                   pure (pgm, lay'')}) x

              when (regionCount > 0) $ do
                tell ((if nonEmpty then ("subgraph " <> (if needsRegionBraces then "cluster_" else mempty) <> i <> "{\n" <> (if not (null inputNames) || needsRegionBraces then extraClusterAnnotation ann p else "")) else mempty) <>
                      (if null inputNames && not needsRegionBraces then mempty else "label=\"" <> T.unpack nm <> "\";\nlabelloc = \"t\";\nlabeljust=\"l\";\ncolor = \"black\";\n") <>
                      (if null inputNames then mempty else inputNode <> "[shape=none, label=<<TABLE " <> tblAttrs <> ">" <> mkPortTable td inputNames <> "</TABLE>>];\n{rank = min; " <> inputNode <> "; }\n"))

              ((_, output), (_, _, needsRegionBraces, hasOps)) <-
                  flip runStateT (mempty :: M.Map VarName Int, 0 :: Int, False, False) $
                  getOutput d (fmapLayout Functor.InL input') id
                       (\OperandInfo { opNameTemplate = nm@(VarName nmTxt) } -> do
                          (m, n, rb, ops) <- get
                          let (m', i) = case M.lookup nm m of
                                          Nothing -> (M.insert nm 1 m, 0)
                                          Just  i -> (M.insert nm (i + 1) m, i)
                              n' | i == 0 = T.unpack nmTxt
                                 | otherwise = T.unpack nmTxt <> show i
                          put (m', n + 1, rb, ops)

                          pure (Functor.InR (Const (n, Port { portLabel = n', portName = "n" <> show n }))))
                       x'

            -- Take all output layouts
            if regionCount > 0
              then do
                -- Only do if we have outputs
                tell (if null outputPorts then mempty
                      else ("  " <> outputNode <> "[shape=none,label=<<TABLE " <> tblAttrs <> ">" <> mkPortTable td outputPorts <> "<TR><TD>output</TD></TR></TABLE>>];\n{ rank = max; " <> outputNode <> "; }\n"))
                tell (if nonEmpty then "}" else mempty)
              else do
                unless (null outputPorts) $ do -- If we have no produced values, then don't emit
                  let colUnits = lcm (max 1 (length inputNames)) (max 1 (length outputPorts))
                      inNameSpan = colUnits `div` length inputNames
                      outNameSpan = colUnits `div` length outputPorts

                      Const attrsList = opAttributes ds (\x@(Attr (AttrName n) a) -> Const [T.unpack n <> ":" <> attrFormat fmtr a]) x
                      fmtr = Formatter { formatterType = \ds (TypeW l t) -> case getDialectFromSet ds l of { Dict -> show (formatType t) } }
                      attrs = foldMap (\c -> "<TR><TD COLSPAN=\"" <> show colUnits <> "\">" <> c <> "</TD></TR>") attrsList

                  tell (i <> "[shape=none,label=<<TABLE " <> tblAttrs <> ">" <> mkPortTable (tdColspan inNameSpan) inputNames <> "<TR>" <> tdColspan colUnits "" (T.unpack nm) <> "</TR>" <> attrs <> mkPortTable (tdColspan outNameSpan) outputPorts <> "</TABLE>>" <> extraNodeAnnotation ann p <> "];\n")

            tell (connections inputNode)
            pure (nonEmpty, outputNode, output)

formatType :: forall dialect ty pgm. Dialect dialect => dialect pgm (Type ty) -> String
formatType ty =
    let DialectName d = dialectName @dialect
        TypeName t = typeName ty
    in "!" <> T.unpack d <> "." <> T.unpack t
