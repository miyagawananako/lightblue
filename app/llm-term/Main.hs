{-# LANGUAGE OverloadedStrings, ScopedTypeVariables #-}
-- | Builds Wani's proof trees from problems and proof terms a language model wrote.
module Main (main) where

import Control.DeepSeq (rnf)
import Control.Exception (evaluate, try, SomeException)
import Control.Monad (forM, forM_)
import qualified Data.Aeson as Aeson
import Data.Aeson ((.=))
import qualified Data.Aeson.KeyMap as KeyMap
import qualified Data.ByteString.Lazy.Char8 as BLC
import qualified Data.List as List
import qualified Data.List.Split as List
import qualified Data.Map.Strict as Map
import Data.Time.Clock (getCurrentTime, diffUTCTime, NominalDiffTime)
import qualified Data.Text.Lazy as TL
import System.Directory (createDirectoryIfMissing)
import System.Environment (getArgs)
import System.FilePath ((</>))
import System.Mem (performMajorGC)
import System.Timeout (timeout)
import Text.Printf (printf)
import qualified ListT
import qualified Interface.Tree as I
import qualified Interface.Text as IText
import qualified DTS.QueryTypes as QT
import qualified DTS.DTTdeBruijn as DTT
import qualified DTS.UDTTdeBruijn as UDTT
import qualified DTS.TypeChecker as TC
import qualified DTS.Prover.Wani.BackwardRules as BR
import qualified DTS.Prover.Wani.Prove as Prove
import qualified LlmTerm
import DttJson ()

main :: IO ()
main = do
  args <- getArgs
  case args of
    ["--llm-term-selftest"] -> LlmTerm.llmTermSelfTest
    ("--llm-build":rest) -> llmBuildMain rest
    _ -> error "Usage: llmTerm --llm-term-selftest | --llm-build [--sequential] [--no-plain-search] problems.jsonl outDir"

-- ============================================
-- --llm-build: training data from problems and proof terms a language model wrote
-- ============================================

llmBuildMain :: [String] -> IO ()
llmBuildMain args =
  llmBuild ("--sequential" `notElem` args) ("--no-plain-search" `notElem` args)
           (filter (`notElem` ["--sequential", "--no-plain-search"]) args)

-- | The first argument is `QT.concurrent` for both the plain search and the build; the
-- second, whether to run the plain search, which generating data does not need.
llmBuild :: Bool -> Bool -> [String] -> IO ()
llmBuild concurrent plainSearch args = case args of
  [problemsFile, outDir] -> do
    createDirectoryIfMissing True outDir
    -- Each line is read twice: as a problem, and as the object accepted.jsonl extends.
    rawLines <- filter (not . BLC.null) . BLC.lines <$> BLC.readFile problemsFile
    outcomes <- forM (zip [1 :: Int ..] rawLines) $ \(idx, raw) ->
      case (,) <$> Aeson.eitherDecode raw <*> Aeson.eitherDecode raw of
        Left err -> do
          putStrLn $ printf "[%d] not read: %s" idx err
          return (printf "%d\t-\t-\tnot read\t%s" idx (oneLine err), Nothing)
        Right (problem, object) -> do
          (row, built) <- llmBuildOne concurrent plainSearch idx problem
          return (row, fmap ((,) object) built)
    writeFile (outDir </> "results.tsv") $ unlines $
      List.intercalate "\t" ["idx", "name", "logic", "stage", "detail", "search", "searchTime", "trees", "buildTime", "typeCheck", "pairs", "forwardPairs", "depth9", "height", "proofDepth", "wellFormed"]
      : map fst outcomes
    BLC.writeFile (outDir </> "accepted.jsonl") $ BLC.unlines
      [ Aeson.encode (Aeson.Object (KeyMap.union (builtFields b) object)) | (_, Just (object, b)) <- outcomes ]
    let rules = concatMap (map snd . builtPairs . snd) [b | (_, Just b) <- outcomes]
        stageCount s = length [() | (row, _) <- outcomes, (List.splitOn "\t" row !! 3) == s]
        labels = Map.fromListWith (+) [ (show l, 1 :: Int) | r <- rules, Just l <- [BR.dttruleToRuleLabel r] ]
    putStrLn ""
    putStrLn $ "Problems:        " ++ show (length outcomes)
    forM_ ["not read", "not converted", "ill-formed", "no tree", "tree"] $ \s ->
      putStrLn $ printf "  %-14s %d" (s ++ ":") (stageCount s)
    putStrLn $ "Accepted:        " ++ (outDir </> "accepted.jsonl")
    putStrLn $ "Pairs:           " ++ show (length rules)
    putStrLn $ "Rule labels:     " ++ show (Map.toList labels)
    putStrLn $ "Plain search:    " ++ if not plainSearch then "skipped" else if concurrent then "concurrent" else "sequential"
  _ -> error "Usage: llmTerm --llm-build [--sequential] [--no-plain-search] problems.jsonl outDir"
  where
    oneLine = map (\c -> if c `elem` ("\t\n\r" :: String) then ' ' else c)

-- | A problem whose term Wani built a tree from.
data Built = Built
  { builtSearch     :: Maybe String  -- ^ Nothing when the plain search is skipped
  , builtSearchTime :: Maybe Double
  , builtTrees      :: Int
  , builtQuery      :: DTT.ProofSearchQuery
  , builtPairs      :: [(DTT.Judgment, QT.DTTrule)]  -- ^ of the first tree, goals only
  , builtForward    :: Int  -- ^ nodes of the first tree left out of builtPairs as forward
  , builtWellFormed :: String  -- ^ LlmTerm.checkWellFormed
  , builtDepth9     :: String
  , builtHeight     :: Int
  , builtProofDepth :: Int
  }

builtFields :: Built -> Aeson.Object
builtFields b = KeyMap.fromList
  [ "search" .= builtSearch b
  , "searchTime" .= builtSearchTime b
  , "trees" .= builtTrees b
  , "pairs" .= length (builtPairs b)
  , "forwardPairs" .= builtForward b
  , "wellFormed" .= builtWellFormed b
  , "ruleLabels" .= Map.fromListWith (+) [ (show l, 1 :: Int) | (_, r) <- builtPairs b, Just l <- [BR.dttruleToRuleLabel r] ]
  , "query" .= builtQuery b
  , "judgmentRules" .= builtPairs b
  , "depth9" .= builtDepth9 b
  , "height" .= builtHeight b
  , "proofDepth" .= builtProofDepth b
  ]

-- | One problem: convert it, record whether plain Wani proves it on its own, and build
-- Wani's tree from the term.
llmBuildOne :: Bool -> Bool -> Int -> LlmTerm.LlmProblem -> IO (String, Maybe Built)
llmBuildOne concurrent plainSearch idx problem = do
  let name = LlmTerm.lpName problem
      row stage detail rest = List.intercalate "\t" ([show idx, name, LlmTerm.lpLogic problem, stage, oneLine detail] ++ rest)
  putStr $ printf "[%d] %s: " idx name
  let settingFor el = QT.defaultProofSearchSetting { QT.maxDepth = Just 9, QT.maxTime = Just 30000, QT.logicSystem = Just (LlmTerm.elLogic el), QT.concurrent = concurrent }
  converted <- either (return . Left) (\el -> LlmTerm.fillEquations (settingFor el) el)
                 (LlmTerm.elaborateProblem problem)
  case converted of
    Left err -> do
      putStrLn $ "not converted: " ++ err
      return (row "not converted" err ["-", "-", "-", "-", "-", "-", "-", "-", "-", "-", "-"], Nothing)
    Right el -> do
      let query = LlmTerm.elQuery el
          term = LlmTerm.elTerm el
          searchSetting = settingFor el
          buildSetting = searchSetting { QT.maxDepth = Just 15 }
      searched <- if plainSearch
        then Just <$> try (timeout (120 * 1000000) (runProveWithTree searchSetting query))
        else return Nothing
      let (search, searchSeconds) = case searched of
            Nothing -> ("-", Nothing)
            Just (Left (_ :: SomeException)) -> ("error", Nothing)
            Just (Right Nothing) -> ("timeout", Nothing)
            Just (Right (Just ([], t))) -> ("not proved", Just (realToFrac t :: Double))
            Just (Right (Just (_, t))) -> ("proved", Just (realToFrac t))
          searchTime = maybe "-" (printf "%.3f") searchSeconds :: String
      start <- getCurrentTime
      built <- try $ timeout (60 * 1000000) $ do
        ts <- Prove.proveWithTerm buildSetting query term
        evaluate (length ts) >> return ts
      end <- getCurrentTime
      typeChecked <- typeCheckProof query term
      wellFormed <- LlmTerm.checkWellFormed buildSetting el
      let buildTime = printf "%.3f" (realToFrac (diffUTCTime end start) :: Double) :: String
          termText = TL.unpack (IText.toText term)
      case built of
        -- Membership closes a hypothesis or goal that is no type, so a tree does not show
        -- the problem is well-formed. A check that timed out is not a rejection.
        _ | "ill:" `List.isInfixOf` wellFormed -> do
          putStrLn $ "ill-formed: " ++ wellFormed
          return (row "ill-formed" wellFormed [search, searchTime, "0", buildTime, typeChecked, "0", "0", "-", "-", "-", wellFormed], Nothing)
        Right (Just ts@(tree : _)) -> do
          -- Plain search stops at depth 9, so a tree beyond it is out of its reach.
          built9 <- try $ timeout (60 * 1000000) $ do
            ts9 <- Prove.proveWithTerm buildSetting { QT.maxDepth = Just 9 } query term
            evaluate (length ts9)
          let (pairs, forwardPairs) = treePairs tree
              -- Not yes/no, which read as JSeM's answers (the hypothesis or its negation is proved).
              depth9 = case built9 of
                Left (_ :: SomeException) -> "error"
                Right Nothing -> "timeout"
                Right (Just 0) -> "exceeds"
                Right (Just _) -> "fits"
          putStrLn $ printf "tree (%d), %d pairs (+%d forward), depth 9: %s; plain Wani %s" (length ts) (length pairs) (length forwardPairs) depth9 search
          let height = treeHeight tree
              steps = proofDepth tree
          return ( row "tree" termText [search, searchTime, show (length ts), buildTime, typeChecked, show (length pairs), show (length forwardPairs), depth9, show height, show steps, wellFormed]
                 , Just (Built (search <$ searched) searchSeconds (length ts) query pairs (length forwardPairs) wellFormed depth9 height steps) )
        other -> do
          let detail = case other of
                Left (e :: SomeException) -> "error: " ++ takeWhile (/= '\n') (show e)
                Right Nothing -> "timeout"
                _ -> "no tree"
          putStrLn $ printf "%s; plain Wani %s" detail search
          return (row "no tree" (detail ++ ": " ++ termText) [search, searchTime, "0", buildTime, typeChecked, "0", "0", "-", "-", "-", wellFormed], Nothing)
  where
    oneLine = map (\c -> if c `elem` ("\t\n\r" :: String) then ' ' else c)

-- | Nodes on the longest path, type-checking branches included, as Wani's depth limit
-- counts them (a tree of height h needs a limit of about h - 1).
treeHeight :: I.Tree r a -> Int
treeHeight t = 1 + maximum (0 : map treeHeight (I.daughters t))

-- | Rules on the longest path of the proof proper, the number of steps a generated
-- problem is asked for: only judgments that prove a proposition count, not those that
-- form a type or name an individual, function or predicate, nor leaves.
proofDepth :: I.Tree r DTT.Judgment -> Int
proofDepth t
  | notProof (DTT.typ (I.node t)) || null (I.daughters t) = 0
  | otherwise = 1 + maximum (map proofDepth (I.daughters t))
  where
    notProof ty = case ty of
      DTT.Type -> True
      DTT.Kind -> True
      DTT.Entity -> True
      DTT.Pi a b -> notProof a && notProof b
      _ -> False

-- | Pre-order, the same order as proofNodePairs on the NeuralWani line, with the
-- nodes Wani did not pick a rule for split off: a classifier only reorders the backward
-- rules tried on a goal, and a node of a forward derivation (what membership returns,
-- and the function or disjunction that piElim and disjElim take from the context) is
-- no such choice. Returns (goal pairs, forward pairs).
treePairs :: I.Tree QT.DTTrule DTT.Judgment -> ([(DTT.Judgment, QT.DTTrule)], [(DTT.Judgment, QT.DTTrule)])
treePairs = go False Nothing 0
  where
    go inForward parent idx t = (goal ++ concatMap fst below, forward ++ concatMap snd below)
      where
        rule = I.ruleName t
        pair = (I.node t, rule)
        -- Var, Con, SigmaE and IqE only head a forward tree or a membership node, so
        -- every child of one is forward.
        forward' = inForward || parent `elem` map Just [QT.Var, QT.Con, QT.SigmaE, QT.IqE]
                             || (parent `elem` map Just [QT.PiE, QT.DisjE] && idx == (0 :: Int))
        (goal, forward) = if forward' then ([], [pair]) else ([pair], [])
        below = zipWith (go forward' (Just rule)) [0 ..] (I.daughters t)

runProveWithTree :: QT.ProofSearchSetting -> DTT.ProofSearchQuery
                 -> IO ([I.Tree QT.DTTrule DTT.Judgment], NominalDiffTime)
runProveWithTree setting query@(DTT.ProofSearchQuery sig ctx typ) = do
  -- Keep evaluating the query and collecting garbage out of the measured time.
  evaluate $ rnf (sig, ctx, typ)
  performMajorGC
  startTime <- getCurrentTime
  maybeTree <- ListT.head (Prove.prove' setting query)
  endTime <- getCurrentTime
  return (maybe [] (: []) maybeTree, diffUTCTime endTime startTime)

-- | The type checker throws its failure messages away (list-t's fail), so
-- only the outcome is reported.
typeCheckProof :: DTT.ProofSearchQuery -> DTT.Preterm -> IO String
typeCheckProof (DTT.ProofSearchQuery sig ctx goal) term = do
  let query = UDTT.toUDTTJudgment (DTT.Judgment sig ctx term goal)
      checker = TC.typeCheck (TC.nullProver QT.defaultProofSearchSetting) False
  r <- try $ timeout (60 * 1000000) $ ListT.head (checker query)
  return $ case r of
    Left (e :: SomeException) -> "error: " ++ map (\c -> if c `elem` ("\t\n\r" :: String) then ' ' else c) (show e)
    Right Nothing             -> "timeout"
    Right (Just Nothing)      -> "rejected"
    Right (Just (Just _))     -> "accepted"
