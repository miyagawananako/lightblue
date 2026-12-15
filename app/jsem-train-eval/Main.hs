{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}

-- | 保存されたJSeMProblemDataを使って学習し、prove'関数で速度を比較するプログラム
--
-- 前提: collectTypeCheckTrees-exe でJSeMProblemDataを事前に保存しておく
--
-- 機能:
-- 1. 保存されたJSeMProblemDataを読み込み
-- 2. judgmentとruleのペアで学習
-- 3. 学習したモデルを使ってNeuralWaniを構築
-- 4. テストデータに対してNormalProverとNeuralWaniProverで証明探索を実行
-- 5. 速度を比較してレポート出力

module Main (main) where

import Control.Monad (forM, forM_, when)
import Control.DeepSeq (rnf)
import Data.Char (isAlphaNum)
import Control.Exception (evaluate, try, bracket, SomeException)
import System.Random.Shuffle (shuffleM)
import System.Directory (createDirectoryIfMissing, doesDirectoryExist, doesFileExist)
import System.FilePath ((</>))
import qualified Data.Text.Lazy as TL     --text
import qualified Data.Text.Lazy.IO as TL  --text
import Data.Time.LocalTime (getZonedTime, zonedTimeToLocalTime)
import Data.Time.Clock (getCurrentTime, diffUTCTime, NominalDiffTime)
import qualified Data.Time as Time
import qualified Data.ByteString as B     --bytestring
import Data.Store (Store, encode, decode)
import qualified GHC.Generics as G
import Data.Ord (Down(..))
import Text.Read (readMaybe)
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.List as List
import qualified Data.List.Split as List
import System.Environment (getArgs)
import System.Process (readProcessWithExitCode)
import System.Exit (ExitCode(..), exitSuccess)
import System.IO (hSetBuffering, stdout, BufferMode(..))
import System.Mem (performGC, performMajorGC, performMinorGC)
import Text.Printf (printf)
import qualified ListT
import qualified Interface.Tree as I
import qualified Interface.Text as IText
import Data.Maybe (mapMaybe, catMaybes, isNothing)
import Data.IORef (newIORef, readIORef, modifyIORef', atomicModifyIORef')
import System.IO.Unsafe (unsafePerformIO)

import qualified DTS.QueryTypes as QT
import qualified DTS.DTTdeBruijn as DTT
import qualified DTS.Prover.Wani.BackwardRules as BR
import qualified DTS.Prover.Wani.Prove as Prove
import qualified DTS.Prover.Wani.WaniBase as WB
import qualified DTS.Prover.Wani.Arrowterm as A
import qualified DTS.Prover.Wani.SearchLog as SL
import qualified DTS.DTTdeBruijn as DdB
import qualified Data.Aeson as Aeson
import Data.Aeson ((.=))
import qualified Data.ByteString.Lazy as BL

-- hasktorch関連のインポート
import Torch.Tensor       (Tensor(..), asValue, asTensor, toDevice)
import Torch.Device       (Device(..), DeviceType(..))
import Torch.Functional   (Dim(..), nllLoss', argmax, KeepDim(..))
import Torch.NN           (sample, flattenParameters)
import Torch.Optim        (mkAdam)
import Torch.Train        (update, saveParams)
import Torch.Serialize    (loadParams)
import Torch.Control      (mapAccumM)

-- 可視化と評価用のツール
import ML.Exp.Chart (drawLearningCurve, drawConfusionMatrix)
import ML.Exp.Classification (showClassificationReport)

-- プロジェクト固有のモジュール
import DTS.Prover.NeuralWani.SplitJudgment (Token(..), splitJudgment, DelimiterToken(..), 
                                            dttruleToRuleLabel)
import DTS.Prover.NeuralWani.Forward (HypParams(..), Params(..), forwardBatch, predictRule)

-- ============================================
-- データ型定義
-- ============================================

-- | JSeM問題から抽出したデータ
-- 1つのJSeM問題に対して、複数の(Judgment, Rule)ペアと1つの推論問題を持つ
data JSeMProblemData = JSeMProblemData
  { jspJsemId          :: String                       -- ^ JSeM ID
  , jspJudgmentRules   :: [(DTT.Judgment, QT.DTTrule)] -- ^ 型チェック証明木から抽出した(Judgment, Rule)ペア
  , jspInferenceQuery  :: Maybe DTT.ProofSearchQuery   -- ^ 推論問題（prove'に渡す問題）
  } deriving (Show, G.Generic, Store)

-- | JSeMファイルごとのデータ
data JSeMFileData = JSeMFileData
  { jfdFileName :: String              -- ^ JSeMファイル名（例: "Adjectives"）
  , jfdProblems :: [JSeMProblemData]   -- ^ そのファイルに含まれる問題データ
  } deriving (Show, G.Generic, Store)

-- | JSeMファイル名のリスト（collectTypeCheckTrees.hsと同じ）
jsemFileNames :: [String]
jsemFileNames = 
  [ "Adjectives"
  , "CompoundAdjective"
  , "GeneralizedQuantifier"
  , "TemporalReference"
  , "Attitudes"
  , "NP"
  , "Verbs"
  , "NominalAnaphora"
  ]

-- | すべてのラベル（RuleLabel）のリスト
allLabels :: [BR.RuleLabel]
allLabels = [minBound..]

-- | すべてのトークンのリスト
allTokens :: [Token]
allTokens = [minBound..]

-- | 元データのフィルタリング用のDTTruleリスト
backwardRules :: [QT.DTTrule]
backwardRules = [QT.PiF, QT.SigmaF, QT.IqF, QT.Var, QT.Con, QT.PiI, QT.SigmaI, QT.PiE, QT.TopI, QT.DisjI, QT.DisjE, QT.DisjF, QT.DNE, QT.EFQ]

formationRules :: [QT.DTTrule]
formationRules = [QT.TypeF, QT.PiF, QT.SigmaF, QT.DisjF, QT.BotF, QT.TopF, QT.EnumF, QT.IqF, QT.NatF]

-- | 証明探索の評価結果
data ProofSearchEvalResult = ProofSearchEvalResult
  { pseIndex           :: Int               -- ^ テストケース番号
  , pseJsemId          :: String            -- ^ JSeM ID
  , pseNormalTime      :: NominalDiffTime   -- ^ NormalProverの時間
  , pseNeuralTime      :: NominalDiffTime   -- ^ NeuralWaniProverの時間
  , pseNormalSuccess   :: Bool              -- ^ NormalProverで証明成功したか
  , pseNeuralSuccess   :: Bool              -- ^ NeuralWaniProverで証明成功したか
  , pseNormalHeight    :: Maybe Int         -- ^ NormalProverが最初に返した証明木の高さ
  , pseNeuralHeight    :: Maybe Int         -- ^ NeuralWaniProverが最初に返した証明木の高さ
  } deriving (Show)

-- | Proverの設定
data ProverConfig = ProverConfig
  { cfgMaxDepth     :: Int
  , cfgMaxTime      :: Int
  , cfgConcurrent   :: Maybe Bool  -- ^ Nothing: wani's default (concurrent unless logging)
  , cfgStartDepth   :: Maybe Int   -- ^ Nothing: iterative deepening from depth 1
  , cfgCacheScope   :: CacheScope
  , cfgCode         :: CodeInfo
  }

-- | 評価結果を格納するデータ型
data EvaluationResult = EvaluationResult
  { erPredictions      :: [(BR.RuleLabel, BR.RuleLabel)]  -- ^ (予測, 正解) のペア
  , erCorrectFlags     :: [Bool]                          -- ^ 各予測が正しかったかどうか
  , erAccuracy         :: Double                          -- ^ 精度
  , erClassificationReport :: TL.Text                     -- ^ 分類レポート
  } deriving (Show)

-- ============================================
-- JSeMProblemDataの読み込み
-- ============================================

-- | JSeMProblemDataをファイルまたはディレクトリから読み込み
-- ディレクトリの場合は全てのJSeMファイルを統合して返す
loadJSeMProblemsFromFile :: FilePath -> IO [JSeMProblemData]
loadJSeMProblemsFromFile path = do
  isDir <- doesDirectoryExist path
  if isDir
    then do
      -- ディレクトリの場合: all.bin があればそれを読み込み、なければ個別ファイルを統合
      let allBinPath = path </> "all.bin"
      allBinExists <- doesFileExist allBinPath  -- ファイルの存在チェックは簡易的
      if not allBinExists
        then do
          -- all.binがあれば優先的に使用
          bytes <- try (B.readFile allBinPath) :: IO (Either SomeException B.ByteString)
          case bytes of
            Right bs -> case decode bs of
              Left _ -> loadFromPerFile path  -- デコード失敗時は個別ファイルから読み込み
              Right problems -> return problems
            Left _ -> loadFromPerFile path  -- ファイルなければ個別ファイルから読み込み
        else loadFromPerFile path
    else do
      -- 単一ファイルの場合
      bytes <- B.readFile path
      case decode bytes of
        Left err -> error $ "Failed to decode JSeMProblemData: " ++ show err
        Right problems -> return problems
  where
    loadFromPerFile dir = do
      problemsPerFile <- loadAllJSeMProblemsFromDir dir
      return $ concatMap snd problemsPerFile

-- | JSeMFileDataを単一ファイルから読み込み
loadJSeMFileData :: FilePath -> IO JSeMFileData
loadJSeMFileData path = do
  bytes <- B.readFile path
  case decode bytes of
    Left err -> error $ "Failed to decode JSeMFileData from " ++ path ++ ": " ++ show err
    Right fileData -> return fileData

-- | ディレクトリから全てのJSeMファイルのデータを読み込み
loadAllJSeMProblemsFromDir :: FilePath -> IO [(String, [JSeMProblemData])]
loadAllJSeMProblemsFromDir outputDir = do
  forM jsemFileNames $ \fileName -> do
    let filePath = outputDir </> fileName ++ ".bin"
    fileData <- loadJSeMFileData filePath
    return (jfdFileName fileData, jfdProblems fileData)

-- ============================================
-- ユーティリティ関数
-- ============================================

-- | 規則の出現回数をカウントする関数
countRule :: [BR.RuleLabel] -> [(BR.RuleLabel, Int)]
countRule rules = List.sortOn (Down . snd) $ Map.toList ruleFreqMap
  where
    ruleFreqMap :: Map.Map BR.RuleLabel Int
    ruleFreqMap = foldr (\word acc -> Map.insertWith (+) word 1 acc) Map.empty rules

-- | データセットをラベル（規則）ごとに分割する関数
splitByLabel :: [([Token], BR.RuleLabel)] -> IO [(BR.RuleLabel, [([Token], BR.RuleLabel)])]
splitByLabel dataset = return $ splitByLabel' dataset Map.empty
  where
    splitByLabel' [] acc = Map.toList acc
    splitByLabel' ((tokens', rule):xs) acc =
      let data' = (tokens', rule)
          acc' = Map.insertWith (++) rule [data'] acc
      in splitByLabel' xs acc'

-- | データセットを訓練・検証・テストに分割する関数
smoothData :: [(BR.RuleLabel, [([Token], BR.RuleLabel)])] -> Maybe Int 
           -> IO ([([Token], BR.RuleLabel)], [([Token], BR.RuleLabel)], [([Token], BR.RuleLabel)])
smoothData splittedData threshold = smoothData' splittedData [] [] []
  where
    smoothData' [] trainDataAcc validDataAcc testDataAcc = return (trainDataAcc, validDataAcc, testDataAcc)
    smoothData' ((_, dataList):remainingData) trainDataAcc validDataAcc testDataAcc = do
      shuffledData <- shuffleM dataList
      let limitedData = case threshold of
            Nothing -> shuffledData
            Just threshold' -> take threshold' shuffledData
          (trainData, restData) = splitAt (length limitedData * 8 `div` 10) limitedData
          (validData, testData) = splitAt (length restData * 5 `div` 10) restData
      smoothData' remainingData (trainDataAcc ++ trainData) (validDataAcc ++ validData) (testDataAcc ++ testData)

-- | The (tokens, rule) pairs a set of problems contributes to the classifier.
-- Same filtering as the JSeM path: backward rules only, formation rules
-- dropped unless includeFormation.
toTokenRulePairs :: DelimiterToken -> Bool -> [JSeMProblemData] -> [([Token], BR.RuleLabel)]
toTokenRulePairs delimiterToken includeFormation problems =
  [ (splitJudgment judgment delimiterToken, ruleLabel)
  | (judgment, dttRule) <- concatMap jspJudgmentRules problems
  , dttRule `elem` backwardRules
  , includeFormation || dttRule `notElem` formationRules
  , Just ruleLabel <- [dttruleToRuleLabel dttRule]
  ]

-- | Shape the training set label by label: keep a share of each label, then cut
-- the frequent labels to cap and repeat the rare ones up to floor'. Both steps
-- are deterministic, so a smaller share is a subset of a larger one and a run
-- can be repeated exactly.
shapeTrainData :: Maybe Double -> Maybe (Int, Int) -> [([Token], BR.RuleLabel)]
               -> IO [([Token], BR.RuleLabel)]
shapeTrainData Nothing Nothing dataset = return dataset
shapeTrainData share limits dataset = do
  byLabel <- splitByLabel dataset
  return $ concatMap (balance . thin . snd) byLabel
  where
    thin xs = case share of
      Nothing -> xs
      Just rate -> stride (max 1 (round (rate * fromIntegral (length xs)))) xs
    balance xs = case limits of
      Nothing -> xs
      Just (floor', cap) -> let kept = take (max 1 cap) xs
                            in take (max (length kept) floor') (cycle kept)
    -- Spread the kept elements over the whole label instead of taking a prefix,
    -- which would be the first problems of the file only.
    stride n xs = let len = length xs
                  in [x | (i, x) <- zip [0 :: Int ..] xs
                        , (i * n) `div` len /= ((i + 1) * n) `div` len]

-- | JSeM問題をシャッフルして分割する関数（問題単位で分割）
splitJSeMProblems :: [JSeMProblemData] -> IO ([JSeMProblemData], [JSeMProblemData])
splitJSeMProblems problems = do
  shuffled <- shuffleM problems
  let n = length shuffled
      nTrainAndValid = n * 9 `div` 10
      (trainAndValid, test) = splitAt nTrainAndValid shuffled
  return (trainAndValid, test)

-- | 時間をフォーマットする
formatTimeNominal :: NominalDiffTime -> TL.Text
formatTimeNominal t = TL.pack $ printf "%.3f sec" (realToFrac t :: Double)

-- ============================================
-- 学習関連の関数
-- ============================================

-- | モデルの学習を行う関数
trainModel :: Device -> HypParams -> [([Token], BR.RuleLabel)] -> [([Token], BR.RuleLabel)] 
           -> Bool -> Int -> Int -> Tensor
           -> IO (Params, [(Float, Float)])
trainModel device hyperParams trainData validData biDirectional iter numberOfBatch learningRate = do
  initModel <- sample hyperParams
  let initOptimizer = mkAdam 0 0.9 0.999 (flattenParameters initModel)

  ((trainedModel, _, bestSoFar), lossesPair) <- mapAccumM [1..iter] (initModel, initOptimizer, Nothing) $ \epoc (model, optimizer, best) -> do
    batches <- randomBatches numberOfBatch trainData

    ((trainedModel', optimizer', _), batchLosses) <- mapAccumM batches (model, optimizer, 0 :: Int) $ \dataList (mdl, opt, i) -> do
      let output' = forwardBatch device mdl biDirectional (map fst dataList)
          loss = nllLoss' (labelTensor device (map snd dataList)) output'
          trainLoss = asValue loss :: Float
      (newModel, newOpt) <- update mdl opt loss learningRate
      -- GPU memory is released only when GC finalizes the tensors. A minor GC
      -- frees this batch's; the major one, which walks the whole dataset, is
      -- needed for those that outlived a minor GC, such as the old parameters.
      if i `mod` 100 == 99 then performMajorGC else performMinorGC
      print $ "epoch " ++ show epoc ++ " i " ++ show i ++ " trainingLoss " ++ show trainLoss
      return ((newModel, newOpt, i + 1), trainLoss)

    -- Once an epoch, on the model it ends with. Run per batch, as it was, this
    -- costs a pass over validData for every batch of every epoch.
    avgValidLoss <- meanLoss device trainedModel' biDirectional validData
    let avgTrainLoss = sum batchLosses / fromIntegral (length batchLosses)
    putStrLn $ "epoch " ++ show epoc ++ " avgTrainLoss " ++ show avgTrainLoss ++ " avgValidLoss " ++ show avgValidLoss
    putStrLn "----------------"

    let best' = case best of
          Just (bestLoss, _, _) | bestLoss <= avgValidLoss -> best
          _ -> Just (avgValidLoss, epoc, trainedModel')
    return ((trainedModel', optimizer', best'), (avgTrainLoss, avgValidLoss))

  -- The epoch with the lowest validation loss, not the last one: a smaller
  -- training set reaches its best epoch sooner, so the points of a learning
  -- curve would otherwise not be comparable.
  case bestSoFar of
    Just (bestLoss, bestEpoch, bestModel) -> do
      putStrLn $ "Keeping the model from epoch " ++ show bestEpoch ++ " (validLoss " ++ show bestLoss ++ ")"
      return (bestModel, lossesPair)
    Nothing -> return (trainedModel, lossesPair)

-- | Batches of samples drawn at random. Batches of similar lengths run about
-- 1.5 times as fast, but tie which samples are learned together to length.
randomBatches :: Int -> [a] -> IO [[a]]
randomBatches size dataset = filter ((== size) . length) . List.chunksOf size <$> shuffleM dataset

-- | Batches for evaluation. Larger ones run no faster and make cuDNN take
-- several GB of GPU memory.
evaluationBatches :: [([Token], a)] -> [[([Token], a)]]
evaluationBatches = List.chunksOf 32 . List.sortOn (length . fst)

labelTensor :: Device -> [BR.RuleLabel] -> Tensor
labelTensor device labels = toDevice device (asTensor (map fromEnum labels :: [Int]))

-- | The mean loss per sample.
meanLoss :: Device -> Params -> Bool -> [([Token], BR.RuleLabel)] -> IO Float
meanLoss device model biDirectional dataset = do
  weighted <- forM (evaluationBatches dataset) $ \batch -> do
    let output' = forwardBatch device model biDirectional (map fst batch)
        loss = asValue (nllLoss' (labelTensor device (map snd batch)) output') :: Float
    performMinorGC
    return (loss * fromIntegral (length batch))
  return (sum weighted / fromIntegral (length dataset))

-- ============================================
-- 評価関連の関数
-- ============================================

-- | テストデータに対する予測と評価
evaluateModel :: Device -> Params -> [([Token], BR.RuleLabel)] -> Bool -> IO EvaluationResult
evaluateModel device model testData biDirectional = do
  results <- fmap concat $ forM (evaluationBatches testData) $ \batch -> do
    let output' = forwardBatch device model biDirectional (map fst batch)
        predicted = map toEnum (asValue (argmax (Dim 1) RemoveDim output') :: [Int]) :: [BR.RuleLabel]
    performMinorGC
    return [ (p, gt, p == gt) | (p, (_, gt)) <- zip predicted batch ]
  
  let predictions = map (\(p, gt, _) -> (p, gt)) results
      correctFlags = map (\(_, _, correct) -> correct) results
      numCorrect = length $ filter id correctFlags
      accuracy = fromIntegral numCorrect / fromIntegral (length correctFlags)
      classReport = TL.fromStrict $ showClassificationReport (length allLabels) predictions
  
  return EvaluationResult
    { erPredictions = predictions
    , erCorrectFlags = correctFlags
    , erAccuracy = accuracy
    , erClassificationReport = classReport
    }

-- ============================================
-- 補助関数
-- ============================================

-- | ファイル名に使えない/使いづらい文字を置換
sanitize :: String -> String
sanitize = map rep
  where
    rep c | isAlphaNum c || c == '-' || c == '_' = c
          | otherwise = '_'

-- | 評価結果をファイルに保存
saveEvaluationReport :: FilePath -> String -> EvaluationResult -> [BR.RuleLabel] -> IO ()
saveEvaluationReport outputDir suffix result labels = do
  let classificationReportFile = outputDir </> ("classification-report" ++ suffix ++ ".txt")
      confusionMatrixFile = outputDir </> ("confusion-matrix" ++ suffix ++ ".png")
  
  TL.writeFile classificationReportFile (erClassificationReport result)
  putStrLn $ "Classification report saved to: " ++ classificationReportFile
  
  drawConfusionMatrix confusionMatrixFile (length labels) (erPredictions result)
  putStrLn $ "Confusion matrix saved to: " ++ confusionMatrixFile
  
  putStrLn $ "Accuracy: " ++ show (erAccuracy result)

-- ============================================
-- 証明探索（評価）関連の関数
-- ============================================

-- | Runs an action with a search log that streams its events to
-- <dir>/<name>.jsonl while the search goes on, so Express can later render
-- the very search that was measured instead of re-running it. Building the
-- tree, stats and flame graph here would need every event in memory at once,
-- which a depth-9 search does not fit into; Express builds them on demand.
withFileSearchLog :: FilePath -> String -> (SL.SearchLog -> IO a) -> IO a
withFileSearchLog dir name act = do
  createDirectoryIfMissing True dir
  bracket (SL.newFileSearchLog (dir </> (name ++ ".jsonl"))) SL.closeSearchLog act

-- | prove' を使って証明探索を実行し、最初の証明木を取得する
runProveWithTree :: Maybe SL.SearchLog -> QT.ProofSearchSetting -> DTT.ProofSearchQuery
                 -> IO ([I.Tree QT.DTTrule DTT.Judgment], NominalDiffTime)
runProveWithTree mLog setting query = do
  -- 計測に入る前に、クエリを完全評価してGCを実行（ウォームアップ/環境ノイズ除去）
  evaluate $ rnf query
  performMajorGC
  startTime <- getCurrentTime

  let prover = Prove.prove'WithLog mLog setting
  
  maybeTree <- ListT.head (prover query)
  let trees = case maybeTree of
        Nothing -> []
        Just tree -> [tree]
  
  endTime <- getCurrentTime
  let elapsedTime = diffUTCTime endTime startTime
  
  return (trees, elapsedTime)

-- ============================================
-- 証明木出力関連の関数（evaluate/Main.hs に準拠）
-- ============================================

-- | 証明木をテキストファイルに出力
writeProofTreeText :: FilePath -> I.Tree QT.DTTrule DTT.Judgment -> IO ()
writeProofTreeText filepath tree = do
  let content = IText.toText tree
  TL.writeFile filepath content

-- | 証明木をHTML（MathML）形式でファイルに出力
writeProofTreeHTML :: FilePath -> I.Tree QT.DTTrule DTT.Judgment -> IO ()
writeProofTreeHTML filepath tree = do
  content <- Prove.display tree
  TL.writeFile filepath content

-- | 証明木を複数の形式で出力（全ての証明木を出力）
writeProofTrees :: FilePath -> String -> [I.Tree QT.DTTrule DTT.Judgment] -> IO ()
writeProofTrees baseDir baseName trees = do
  createDirectoryIfMissing True baseDir
  case trees of
    [] -> do
      let noProofFile = baseDir </> (baseName ++ "_no_proof.txt")
      writeFile noProofFile "No proof found."
    _ -> do
      forM_ (zip [1 :: Int ..] trees) $ \(i, tree) -> do
        let txtPath = baseDir </> (baseName ++ printf "_proof_%02d.txt" i)
            htmlPath = baseDir </> (baseName ++ printf "_proof_%02d.html" i)
        writeProofTreeText txtPath tree
        writeProofTreeHTML htmlPath tree

-- | NeuralWaniを構築する関数（学習済みモデルから）
-- The cache must be created in IO: made with `unsafePerformIO $ newIORef`,
-- GHC is free to share one cache between all the calls.
buildNeuralWani :: Device -> Params -> Bool -> Maybe Int -> DelimiterToken 
                -> IO (WB.Goal -> [BR.RuleLabel] -> [BR.RuleLabel])
buildNeuralWani device model biDirectional topK delimiterToken = do
  cacheRef <- newIORef (Map.empty :: Map.Map DdB.Judgment [BR.RuleLabel])
  return $ \goal availableRuleLabels ->
    let maybeJudgment = WB.goal2NeuralWaniJudgement goal
    in case maybeJudgment of
      Just judgment ->
        let predictedRuleLabels = unsafePerformIO $ do
              cache <- readIORef cacheRef
              case Map.lookup judgment cache of
                Just cachedResult -> 
                  return cachedResult
                Nothing -> do
                  let result = predictRule device model judgment biDirectional topK delimiterToken
                  modifyIORef' cacheRef (Map.insert judgment result)
                  return result
            
            filteredRuleLabels = filter (`elem` availableRuleLabels) predictedRuleLabels
        in filteredRuleLabels
      Nothing -> availableRuleLabels

-- | Puts first the rule the problem's own proof used, to bound what reordering
-- rules can save. Goals are keyed without the proof term, which search lacks.
buildOracleRules :: JSeMProblemData
                 -> IO (WB.Goal -> [BR.RuleLabel] -> [BR.RuleLabel], IO (Int, Int))
buildOracleRules problem = do
  countsRef <- newIORef (0 :: Int, 0 :: Int)
  let proofRules = Map.fromListWith (\_ first -> first)
        [ ((DdB.contxt judgment, DdB.typ judgment), ruleLabel)
        | (judgment, dttRule) <- jspJudgmentRules problem
        , Just ruleLabel <- [dttruleToRuleLabel dttRule]
        ]
      order goal availableRuleLabels =
        let proofRule = WB.goal2NeuralWaniJudgement goal
              >>= \judgment -> Map.lookup (DdB.contxt judgment, DdB.typ judgment) proofRules
            applied = maybe False (`elem` availableRuleLabels) proofRule
            counted = unsafePerformIO $ do
              atomicModifyIORef' countsRef $ \(hits, misses) ->
                (if applied then (hits + 1, misses) else (hits, misses + 1), ())
              return proofRule
        in case counted of
             Just rule | applied -> rule : filter (/= rule) availableRuleLabels
             _ -> availableRuleLabels
  return (order, readIORef countsRef)

-- | As 'buildOracleRules', for candidates (a rule with the hypothesis it uses).
-- A candidate's fresh constants stand for its subgoals' proofs, so they match anything.
buildOracleCandidates :: JSeMProblemData
                      -> IO (WB.Goal -> [WB.SubGoalSet] -> [WB.SubGoalSet], IO (Int, Int, Int, Int))
buildOracleCandidates problem = do
  countsRef <- newIORef (0 :: Int, 0 :: Int, 0 :: Int, 0 :: Int)
  -- A proof has many goals of the same context and type, such as the
  -- formation goals of type `type`, so every term of the proof is kept.
  let proofTerms = Map.fromListWith (flip (++))
        [ ((DdB.contxt judgment, DdB.typ judgment), [(DdB.trm judgment, ruleLabel)])
        | (judgment, dttRule) <- jspJudgmentRules problem
        , Just ruleLabel <- [dttruleToRuleLabel dttRule]
        ]
      rank goal subGoalSets =
        let (sig, _) = WB.conFromGoal goal
            proof = WB.goal2NeuralWaniJudgement goal
              >>= \judgment -> Map.lookup (DdB.contxt judgment, DdB.typ judgment) proofTerms
            builds proofs subGoalSet = any (`buildsOne` subGoalSet) proofs
            buildsOne (proofTerm, proofRule) (WB.SubGoalSet rule tree _ (dSide, _)) =
              dttruleToRuleLabel rule == Just proofRule
              && termMatches sig (DdB.betaReduce $ A.arrow2DT $ A.termfromAJudgment dSide) (DdB.betaReduce proofTerm)
              && usesTree tree (DdB.betaReduce proofTerm)
            (matching, rest) = maybe ([], subGoalSets) (\p -> List.partition (builds p) subGoalSets) proof
            counted = unsafePerformIO $ do
              atomicModifyIORef' countsRef $ \(none, zero, one, several) -> flip (,) () $ case (proof, length matching) of
                (Nothing, _) -> (none + 1, zero, one, several)
                (_, 0) -> (none, zero + 1, one, several)
                (_, 1) -> (none, zero, one + 1, several)
                _ -> (none, zero, one, several + 1)
              return (matching ++ rest)
        in counted
  return (rank, readIORef countsRef)
  where
    termMatches sig candidate proofTerm = case candidate of
      DdB.Con name | isNothing (lookup name sig) -> True
      _ -> let (shape, children) = splitTerm candidate
               (shape', children') = splitTerm proofTerm
           in shape == shape' && length children == length children'
              && and (zipWith (termMatches sig) children children')
    splitTerm term = case term of
      DdB.Pi a b -> (DdB.Pi hole hole, [a, b])
      DdB.Lam m -> (DdB.Lam hole, [m])
      DdB.App m n -> (DdB.App hole hole, [m, n])
      DdB.Not a -> (DdB.Not hole, [a])
      DdB.Sigma a b -> (DdB.Sigma hole hole, [a, b])
      DdB.Pair m n -> (DdB.Pair hole hole, [m, n])
      DdB.Proj s m -> (DdB.Proj s hole, [m])
      DdB.Disj a b -> (DdB.Disj hole hole, [a, b])
      DdB.Iota s m -> (DdB.Iota s hole, [m])
      DdB.Unpack p l m n -> (DdB.Unpack hole hole hole hole, [p, l, m, n])
      DdB.Succ n -> (DdB.Succ hole, [n])
      DdB.Natrec p n e f -> (DdB.Natrec hole hole hole hole, [p, n, e, f])
      DdB.Eq a m n -> (DdB.Eq hole hole hole, [a, m, n])
      DdB.Refl a m -> (DdB.Refl hole hole, [a, m])
      DdB.Idpeel p e r -> (DdB.Idpeel hole hole hole, [p, e, r])
      _ -> (term, [])
    hole = DdB.Type
    -- A disjunction elimination's term is all fresh constants, so which
    -- disjunction it eliminates shows only in its forward tree.
    usesTree (Just tree) (DdB.Unpack p l m n) =
      DdB.betaReduce (A.arrow2DT $ A.termfromAJudgment $ A.downSide' tree) `elem` [p, l, m, n]
    usesTree _ _ = True

-- | 単一のJSeM問題に対して証明探索を実行し、時間を計測する
-- 実行順序を交互にすることで、ウォームアップ効果やキャッシュの影響を公平にする
evaluateOneProblem :: ProverConfig 
                   -> (WB.Goal -> [BR.RuleLabel] -> [BR.RuleLabel])  -- ^ NeuralWani関数
                   -> Maybe (WB.Goal -> [WB.SubGoalSet] -> [WB.SubGoalSet])  -- ^ Nothing: wani's order of candidates
                   -> FilePath                                        -- ^ 出力ベースディレクトリ
                   -> Maybe FilePath                                  -- ^ 探索ログの保存先（Nothing なら記録しない）
                   -> Int                                             -- ^ テストケース番号
                   -> JSeMProblemData
                   -> IO (Maybe ProofSearchEvalResult)
evaluateOneProblem config neuralWaniFunc rankCandidates outputBaseDir searchLogDir idx problem =
  case jspInferenceQuery problem of
    Nothing -> return Nothing
    Just query -> do
      -- 共通データの強制評価 (Warm-up)
      evaluate $ rnf query
      
      -- Normal Proverの設定
      let normalSetting = QT.defaultProofSearchSetting {
                QT.maxDepth = Just (cfgMaxDepth config),
                QT.maxTime = Just (cfgMaxTime config),
                QT.concurrent = cfgConcurrent config,
                QT.startDepth = cfgStartDepth config
                }
      
      -- NeuralWani Proverの設定
      let neuralSetting = QT.defaultProofSearchSetting {
                QT.maxDepth = Just (cfgMaxDepth config),
                QT.maxTime = Just (cfgMaxTime config),
                QT.neuralWani = Just neuralWaniFunc,
                QT.rankCandidates = rankCandidates,
                QT.concurrent = cfgConcurrent config,
                QT.startDepth = cfgStartDepth config
                }
      
      -- 実行順序を交互にする（偶数番目と奇数番目で入れ替え）
      -- これにより、ウォームアップやキャッシュの影響を両者で均等にする
      -- 注: runProveWithTree内で計測直前にGCが実行されるため、ここでは不要
      -- 出力用ベース名の作成（インデックス + JSeM ID をサニタイズ）
      let baseName = printf "%03d_%s" idx (sanitize (jspJsemId problem)) :: String

      -- Logging is opt-in: it forces the search to run sequentially, so leaving
      -- it on would silently change what the timings measure.
      let withLog tag act = case searchLogDir of
            Nothing -> act Nothing
            Just dir -> withFileSearchLog dir (baseName ++ "_" ++ tag) (act . Just)

      (normalTrees, normalTime, neuralTrees, neuralTime) <-
        if even idx
        then do
          -- 偶数: Normal → Neural
          (nTrees, nTime) <- withLog "normal" (\ml -> runProveWithTree ml normalSetting query)
          (nnTrees, nnTime) <- withLog "neural" (\ml -> runProveWithTree ml neuralSetting query)
          return (nTrees, nTime, nnTrees, nnTime)
        else do
          -- 奇数: Neural → Normal
          (nnTrees, nnTime) <- withLog "neural" (\ml -> runProveWithTree ml neuralSetting query)
          (nTrees, nTime) <- withLog "normal" (\ml -> runProveWithTree ml normalSetting query)
          return (nTrees, nTime, nnTrees, nnTime)
      
      let normalSuccess = not (null normalTrees)
          neuralSuccess = not (null neuralTrees)

      -- クエリを保存（解けなくても必ず保存）
      let queriesDir = outputBaseDir </> "queries"
      createDirectoryIfMissing True queriesDir
      let queryFile = queriesDir </> (baseName ++ ".txt")
      TL.writeFile queryFile (TL.pack (show query))

      -- 証明木を保存（Normal / Neural）
      let proofBaseDir = outputBaseDir </> "proofTrees"
          normalDir = proofBaseDir </> "normal"
          neuralDir = proofBaseDir </> "neural"
      writeProofTrees normalDir baseName normalTrees
      writeProofTrees neuralDir baseName neuralTrees
      
      return $ Just ProofSearchEvalResult
        { pseIndex         = idx
        , pseJsemId        = jspJsemId problem
        , pseNormalTime    = normalTime
        , pseNeuralTime    = neuralTime
        , pseNormalSuccess = normalSuccess
        , pseNeuralSuccess = neuralSuccess
        , pseNormalHeight  = firstHeight normalTrees
        , pseNeuralHeight  = firstHeight neuralTrees
        }

firstHeight :: [I.Tree r j] -> Maybe Int
firstHeight [] = Nothing
firstHeight (t:_) = Just (height t)
  where height x = 1 + maximum (0 : map height (I.daughters x))

-- ============================================
-- レポート出力関連の関数
-- ============================================

-- | One row per problem, so that the runs can be compared problem by problem
-- (e.g. a McNemar test) without parsing the text report.
saveResultsTsv :: FilePath -> Int -> [ProofSearchEvalResult] -> IO ()
saveResultsTsv outputDir timeLimit results = do
  let file = outputDir </> "results.tsv"
      header = ["idx", "id", "timeLimitMs", "normalSolved", "normalMs", "normalHeight"
               , "neuralSolved", "neuralMs", "neuralHeight"]
      ms t = printf "%.1f" (realToFrac t * 1000 :: Double) :: String
      solved b = if b then "1" else "0"
      height = maybe "-" show
      row r = [ show (pseIndex r), pseJsemId r, show timeLimit
              , solved (pseNormalSuccess r), ms (pseNormalTime r), height (pseNormalHeight r)
              , solved (pseNeuralSuccess r), ms (pseNeuralTime r), height (pseNeuralHeight r) ]
  writeFile file $ unlines $ map (List.intercalate "\t") (header : map row results)
  putStrLn $ "Per-problem results saved to: " ++ file

-- | 評価結果のサマリーを表示
printEvalSummary :: [ProofSearchEvalResult] -> IO ()
printEvalSummary results = do
  putStrLn ""
  putStrLn "============================================"
  putStrLn "=== PROOF SEARCH EVALUATION SUMMARY ==="
  putStrLn "============================================"
  
  let totalTests = length results
      normalSuccessCount = length $ filter pseNormalSuccess results
      neuralSuccessCount = length $ filter pseNeuralSuccess results
  
  putStrLn $ "Total tests: " ++ show totalTests
  putStrLn ""
  
  putStrLn "--- Success Rate ---"
  putStrLn $ "Normal Prover:     " ++ show normalSuccessCount ++ "/" ++ show totalTests
  printf "                   %.1f%%\n" (100.0 * fromIntegral normalSuccessCount / fromIntegral totalTests :: Double)
  putStrLn $ "NeuralWani Prover: " ++ show neuralSuccessCount ++ "/" ++ show totalTests
  printf "                   %.1f%%\n" (100.0 * fromIntegral neuralSuccessCount / fromIntegral totalTests :: Double)
  putStrLn ""
  
  -- 両方成功したものの平均時間
  let bothSuccess = filter (\r -> pseNormalSuccess r && pseNeuralSuccess r) results
  if null bothSuccess
    then putStrLn "No tests where both provers succeeded."
    else do
      let avgNormalTime = sum (map pseNormalTime bothSuccess) / fromIntegral (length bothSuccess)
          avgNeuralTime = sum (map pseNeuralTime bothSuccess) / fromIntegral (length bothSuccess)
          speedup = realToFrac avgNormalTime / realToFrac avgNeuralTime :: Double
      
      putStrLn $ "--- Average Time (both succeeded: " ++ show (length bothSuccess) ++ " tests) ---"
      putStrLn $ "Normal Prover:     " ++ TL.unpack (formatTimeNominal avgNormalTime)
      putStrLn $ "NeuralWani Prover: " ++ TL.unpack (formatTimeNominal avgNeuralTime)
      printf "Speedup: %.2fx\n" speedup
  
  putStrLn ""
  
  -- NeuralWaniのみ成功したもの
  let neuralOnlySuccess = filter (\r -> not (pseNormalSuccess r) && pseNeuralSuccess r) results
  putStrLn $ "NeuralWani only success: " ++ show (length neuralOnlySuccess)
  
  -- NormalProverのみ成功したもの
  let normalOnlySuccess = filter (\r -> pseNormalSuccess r && not (pseNeuralSuccess r)) results
  putStrLn $ "Normal only success: " ++ show (length normalOnlySuccess)

-- | 評価結果をファイルに保存
data CodeInfo = CodeInfo
  { codeBranch      :: String
  , codeCommit      :: String
  , codeSubject     :: String
  , codeUncommitted :: Bool
  }

showCodeInfo :: CodeInfo -> String
showCodeInfo c = codeBranch c ++ " @ " ++ codeCommit c ++ " \"" ++ codeSubject c ++ "\""
  ++ (if codeUncommitted c then " + uncommitted changes" else "")

-- The commit hash alone does not tell which prover a run measured, so the
-- subject line is kept with it.
readCodeInfo :: IO CodeInfo
readCodeInfo = do
  let git args = do
        r <- try (readProcessWithExitCode "git" args "")
        return $ case r of
          Right (ExitSuccess, out, _) -> takeWhile (/= '\n') out
          Right _ -> "unknown"
          Left (_ :: SomeException) -> "unknown"
  branch <- git ["rev-parse", "--abbrev-ref", "HEAD"]
  commit <- git ["rev-parse", "--short", "HEAD"]
  subject <- git ["log", "-1", "--format=%s"]
  r <- try (readProcessWithExitCode "git" ["status", "--porcelain", "--untracked-files=no"] "")
  let uncommitted = case r of
        Right (ExitSuccess, out, _) -> not (null out)
        Right _ -> True
        Left (_ :: SomeException) -> True
  return CodeInfo { codeBranch = branch, codeCommit = commit, codeSubject = subject, codeUncommitted = uncommitted }

saveProofSearchReport :: FilePath -> ProverConfig -> [ProofSearchEvalResult] -> IO ()
saveProofSearchReport outputDir config results = do
  let reportFile = outputDir </> "proof-search-eval-report.txt"
      
  let totalTests = length results
      normalSuccessCount = length $ filter pseNormalSuccess results
      neuralSuccessCount = length $ filter pseNeuralSuccess results
      bothSuccess = filter (\r -> pseNormalSuccess r && pseNeuralSuccess r) results
      avgNormalAll = if totalTests == 0 then 0 else sum (map pseNormalTime results) / fromIntegral totalTests
      avgNeuralAll = if totalTests == 0 then 0 else sum (map pseNeuralTime results) / fromIntegral totalTests
      speedupAll :: Maybe Double
      speedupAll =
        let nt = realToFrac avgNeuralAll :: Double
            tt = realToFrac avgNormalAll :: Double
        in if totalTests == 0 || nt == 0 then Nothing else Just (tt / nt)
      speedupAllStr = "  Speedup (all avg): " ++ maybe "N/A" (\v -> show (fromIntegral (round (v * 100) :: Integer) / 100 :: Double) ++ "x") speedupAll
      
  let reportLines =
        [ "=== Proof Search Evaluation Report ==="
        , ""
        , "Configuration:"
        , "  maxDepth: " ++ show (cfgMaxDepth config)
        , "  startDepth: " ++ maybe "1" show (cfgStartDepth config)
        , "  maxTime: " ++ show (cfgMaxTime config)
        , "  concurrent: " ++ maybe "default" show (cfgConcurrent config)
        , "  cacheScope: " ++ showCacheScope (cfgCacheScope config)
        , "  allProofAtRoot: " ++ show (WB.allProof WB.statusDef)
        , "  code: " ++ showCodeInfo (cfgCode config)
        , ""
        , "Results:"
        , "  Total tests: " ++ show totalTests
        , "  Normal Prover success: " ++ show normalSuccessCount ++ "/" ++ show totalTests
        , "  NeuralWani Prover success: " ++ show neuralSuccessCount ++ "/" ++ show totalTests
        , speedupAllStr
        , ""
        ] ++
        (if null bothSuccess
        then ["  No tests where both provers succeeded."]
        else
          let avgNormalTime = sum (map pseNormalTime bothSuccess) / fromIntegral (length bothSuccess)
              avgNeuralTime = sum (map pseNeuralTime bothSuccess) / fromIntegral (length bothSuccess)
              speedup = realToFrac avgNormalTime / realToFrac avgNeuralTime :: Double
              speedupStr = "  Speedup: " ++ show (fromIntegral (round (speedup * 100) :: Integer) / 100 :: Double) ++ "x"
          in [ "Average Time (both succeeded: " ++ show (length bothSuccess) ++ " tests):"
             , "  Normal Prover: " ++ TL.unpack (formatTimeNominal avgNormalTime)
             , "  NeuralWani Prover: " ++ TL.unpack (formatTimeNominal avgNeuralTime)
             , speedupStr
             ])
      report = unlines reportLines
  
  writeFile reportFile report
  putStrLn $ "Report saved to: " ++ reportFile

-- ============================================
-- TeX レポート生成（JSeM評価用）
-- ============================================

-- | TeXの特殊文字をエスケープ（Lazy Text版）
escapeTeX :: TL.Text -> TL.Text
escapeTeX = TL.concatMap escapeChar
  where
    escapeChar '_' = "\\_"
    escapeChar '#' = "\\#"
    escapeChar '%' = "\\%"
    escapeChar '&' = "\\&"
    escapeChar '$' = "\\$"
    escapeChar '{' = "\\{"
    escapeChar '}' = "\\}"
    escapeChar '^' = "\\^{}"
    escapeChar '~' = "\\~{}"
    escapeChar c   = TL.singleton c

-- | 短い時間フォーマット（Lazy Text）
formatTimeShort :: NominalDiffTime -> TL.Text
formatTimeShort t = TL.pack $ printf "%.3fs" (realToFrac t :: Double)

-- | サマリーTeXの生成（JSeM評価用）
generateSummaryTexJSeM :: [ProofSearchEvalResult] -> TL.Text
generateSummaryTexJSeM results =
  let totalTests = length results
      normalSuccessCount = length $ filter pseNormalSuccess results
      neuralSuccessCount = length $ filter pseNeuralSuccess results
      bothSuccess = filter (\r -> pseNormalSuccess r && pseNeuralSuccess r) results
      avgNormalAll = if totalTests == 0 then 0 else sum (map pseNormalTime results) / fromIntegral totalTests
      avgNeuralAll = if totalTests == 0 then 0 else sum (map pseNeuralTime results) / fromIntegral totalTests
      avgNormalBoth = if null bothSuccess then 0 else sum (map pseNormalTime bothSuccess) / fromIntegral (length bothSuccess)
      avgNeuralBoth = if null bothSuccess then 0 else sum (map pseNeuralTime bothSuccess) / fromIntegral (length bothSuccess)
      avgSpeedupAll :: Maybe Double
      avgSpeedupAll =
        if totalTests == 0 || avgToDouble avgNeuralAll == 0
          then Nothing
          else Just $ avgToDouble avgNormalAll / avgToDouble avgNeuralAll
      avgSpeedupBoth :: Maybe Double
      avgSpeedupBoth = if null bothSuccess then Nothing else Just $ avgToDouble avgNormalBoth / avgToDouble avgNeuralBoth
      avgToDouble x = realToFrac x :: Double
      speedupAllStr = maybe "N/A" (TL.pack . printf "%.2fx") avgSpeedupAll
      speedupStr = maybe "N/A" (TL.pack . printf "%.2fx") avgSpeedupBoth
  in TL.unlines
    [ "\\begin{tabular}{ll}"
    , "\\toprule"
    , "\\textbf{Metric} & \\textbf{Value} \\\\"
    , "\\midrule"
    , "Total tests & " <> TL.pack (show totalTests) <> " \\\\"
    , "Normal success & " <> TL.pack (show normalSuccessCount) <> "/" <> TL.pack (show totalTests) <> " \\\\"
    , "Neural success & " <> TL.pack (show neuralSuccessCount) <> "/" <> TL.pack (show totalTests) <> " \\\\"
    , "\\midrule"
    , "Avg. Normal time (all) & " <> formatTimeNominal avgNormalAll <> " \\\\"
    , "Avg. Neural time (all) & " <> formatTimeNominal avgNeuralAll <> " \\\\"
    , "Speedup (Normal/Neural; all avg) & " <> speedupAllStr <> " \\\\" 
    , "Avg. Normal time (both ok) & " <> formatTimeNominal avgNormalBoth <> " \\\\"
    , "Avg. Neural time (both ok) & " <> formatTimeNominal avgNeuralBoth <> " \\\\"
    , "Speedup (Normal/Neural; both ok avg) & " <> speedupStr <> " \\\\"
    , "\\bottomrule"
    , "\\end{tabular}"
    ]

-- | 詳細結果テーブルの生成（JSeM評価用）
generateResultsTableJSeM :: [ProofSearchEvalResult] -> TL.Text
generateResultsTableJSeM results = TL.unlines $
  [ "\\begin{longtable}{lccccc}"
  , "\\toprule"
  , "\\textbf{JSeM ID} & \\textbf{Normal Time} & \\textbf{Normal OK} & \\textbf{Neural Time} & \\textbf{Neural OK} & \\textbf{Speedup} \\\\"
  , "\\midrule"
  , "\\endhead"
  ] ++ map row results ++
  [ "\\bottomrule"
  , "\\end{longtable}"
  ]
  where
    b2mark True  = "\\checkmark"
    b2mark False = "$\\times$"
    row r = TL.concat
      [ escapeTeX (TL.pack (pseJsemId r)), " & "
      , formatTimeShort (pseNormalTime r), " & "
      , TL.pack (b2mark (pseNormalSuccess r)), " & "
      , formatTimeShort (pseNeuralTime r), " & "
      , TL.pack (b2mark (pseNeuralSuccess r)), " & "
      , TL.pack (printf "%.2fx" (speedup r))
      , " \\\\"
      ]
      where
        speedup x =
          let nt = realToFrac (pseNeuralTime x) :: Double
              tt = realToFrac (pseNormalTime x) :: Double
          in if nt > 0 then tt / nt else 0

-- | TeX本文の生成（JSeM評価用）
generateTexContentJSeM :: ProverConfig -> String -> FilePath -> [ProofSearchEvalResult] -> TL.Text
generateTexContentJSeM config sessionId modelDir results = TL.unlines
  [ "\\documentclass[a4paper,10pt]{article}"
  , "\\usepackage[utf8]{inputenc}"
  , "\\usepackage{booktabs}"
  , "\\usepackage{longtable}"
  , "\\usepackage{geometry}"
  , "\\usepackage{xcolor}"
  , "\\usepackage{colortbl}"
  , "\\usepackage{amssymb}"
  , "\\geometry{margin=1.5cm}"
  , ""
  , "\\title{JSeM Proof Search Evaluation Report}"
  , "\\author{jsem-train-eval}"
  , "\\date{\\today}"
  , ""
  , "\\begin{document}"
  , "\\maketitle"
  , ""
  , "\\section{Configuration}"
  , "\\begin{itemize}"
  , "\\item maxDepth: " <> TL.pack (show (cfgMaxDepth config))
  , "\\item maxTime: " <> TL.pack (show (cfgMaxTime config)) <> " ms"
  , "\\item cacheScope: " <> TL.pack (showCacheScope (cfgCacheScope config))
  , "\\item allProofAtRoot: " <> TL.pack (show (WB.allProof WB.statusDef))
  , "\\item code: \\texttt{" <> escapeTeX (TL.pack (showCodeInfo (cfgCode config))) <> "}"
  , "\\item Session ID: \\texttt{" <> escapeTeX (TL.pack sessionId) <> "}"
  , "\\item Output Directory: \\texttt{" <> escapeTeX (TL.pack modelDir) <> "}"
  , "\\end{itemize}"
  , ""
  , "\\section{Summary}"
  , generateSummaryTexJSeM results
  , ""
  , "\\section{Detailed Results}"
  , generateResultsTableJSeM results
  , ""
  , "\\end{document}"
  ]

-- | TeXレポートを書き出し
writeTexReportJSeM :: FilePath -> ProverConfig -> String -> [ProofSearchEvalResult] -> IO ()
writeTexReportJSeM outputDir config sessionId results = do
  let texFilename = outputDir </> ("proof-search-eval-report_" ++ sessionId ++ ".tex")
  TL.writeFile texFilename (generateTexContentJSeM config sessionId outputDir results)
  putStrLn $ "TeX report written to: " ++ texFilename

-- ============================================
-- メイン関数
-- ============================================

-- | Pulls "--reuse <dir>" out of the argument list, leaving the positional
-- arguments untouched so that existing scripts keep working.
takeReuseOption :: [String] -> (Maybe FilePath, [String])
takeReuseOption ("--reuse":d:rest) = let (m, r) = takeReuseOption rest
                                     in (maybe (Just d) Just m, r)
takeReuseOption (x:rest) = let (m, r) = takeReuseOption rest in (m, x:r)
takeReuseOption [] = (Nothing, [])

takeTimeLimitsOption :: [String] -> (Maybe [Int], [String])
takeTimeLimitsOption ("--timelimits":ts:rest) = let (m, r) = takeTimeLimitsOption rest
                                               in (maybe (Just (map read (List.splitOn "," ts))) Just m, r)
takeTimeLimitsOption (x:rest) = let (m, r) = takeTimeLimitsOption rest in (m, x:r)
takeTimeLimitsOption [] = (Nothing, [])

data CacheScope = CachePerProblem | CachePerTimeLimit
  deriving (Eq)

showCacheScope :: CacheScope -> String
showCacheScope CachePerProblem   = "problem"
showCacheScope CachePerTimeLimit = "timelimit"

takeCacheScopeOption :: [String] -> (Maybe CacheScope, [String])
takeCacheScopeOption ("--cachescope":c:rest) = let (m, r) = takeCacheScopeOption rest
                                              in (maybe (Just (parse c)) Just m, r)
  where parse "problem"   = CachePerProblem
        parse "timelimit" = CachePerTimeLimit
        parse x = error $ "--cachescope must be problem or timelimit: " ++ x
takeCacheScopeOption (x:rest) = let (m, r) = takeCacheScopeOption rest in (m, x:r)
takeCacheScopeOption [] = (Nothing, [])

takeProblemsOption :: [String] -> (Maybe [String], [String])
takeProblemsOption ("--problems":ps:rest) = let (m, r) = takeProblemsOption rest
                                           in (maybe (Just (List.splitOn "," ps)) Just m, r)
takeProblemsOption (x:rest) = let (m, r) = takeProblemsOption rest in (m, x:r)
takeProblemsOption [] = (Nothing, [])

-- | Names the option in the message; a bare read only says "no parse", which
-- in a run script does not say which flag was mistyped.
readOption :: Read a => String -> String -> a
readOption name s = case readMaybe s of
  Just v -> v
  Nothing -> error $ name ++ " takes a number: " ++ s

takeLlmTrainOption :: [String] -> (Maybe (FilePath, FilePath, FilePath), [String])
takeLlmTrainOption ("--llm-train":ps:rest) = let (m, r) = takeLlmTrainOption rest
                                            in (maybe (Just (parse ps)) Just m, r)
  where parse c = case List.splitOn "," c of
          [tr, va, te] -> (tr, va, te)
          _ -> error $ "--llm-train takes three comma separated paths: " ++ c
takeLlmTrainOption (x:rest) = let (m, r) = takeLlmTrainOption rest in (m, x:r)
takeLlmTrainOption [] = (Nothing, [])

takeSubsampleOption :: [String] -> (Maybe Double, [String])
takeSubsampleOption ("--subsample":r:rest) = let (m, rs) = takeSubsampleOption rest
                                             in (maybe (Just (readOption "--subsample" r)) Just m, rs)
takeSubsampleOption (x:rest) = let (m, r) = takeSubsampleOption rest in (m, x:r)
takeSubsampleOption [] = (Nothing, [])

takeBalanceOption :: [String] -> (Maybe (Int, Int), [String])
takeBalanceOption ("--balance":b:rest) = let (m, r) = takeBalanceOption rest
                                         in (maybe (Just (parse b)) Just m, r)
  where parse c = case List.splitOn "," c of
          [lo, hi] -> (readOption "--balance" lo, readOption "--balance" hi)
          _ -> error $ "--balance takes <min>,<max>: " ++ c
takeBalanceOption (x:rest) = let (m, r) = takeBalanceOption rest in (m, x:r)
takeBalanceOption [] = (Nothing, [])

takeEvalProblemsOption :: [String] -> (Maybe FilePath, [String])
takeEvalProblemsOption ("--eval-problems":p:rest) = let (m, r) = takeEvalProblemsOption rest
                                                    in (maybe (Just p) Just m, r)
takeEvalProblemsOption (x:rest) = let (m, r) = takeEvalProblemsOption rest in (m, x:r)
takeEvalProblemsOption [] = (Nothing, [])

takeMaxTestCasesOption :: [String] -> (Maybe Int, [String])
takeMaxTestCasesOption ("--maxtestcases":n:rest) = let (m, r) = takeMaxTestCasesOption rest
                                                   in (maybe (Just (readOption "--maxtestcases" n)) Just m, r)
takeMaxTestCasesOption (x:rest) = let (m, r) = takeMaxTestCasesOption rest in (m, x:r)
takeMaxTestCasesOption [] = (Nothing, [])

takeStartDepthOption :: [String] -> (Maybe Int, [String])
takeStartDepthOption ("--start-depth":n:rest) = let (m, r) = takeStartDepthOption rest
                                                in (maybe (Just (readOption "--start-depth" n)) Just m, r)
takeStartDepthOption (x:rest) = let (m, r) = takeStartDepthOption rest in (m, x:r)
takeStartDepthOption [] = (Nothing, [])

main :: IO ()
main = do
  -- Progress lines go to a log file in background runs; without line
  -- buffering they only show up long after each problem finishes.
  hSetBuffering stdout LineBuffering
  rawArgs <- getArgs
  let (reuseDir, args1) = takeReuseOption rawArgs
      (timeLimitsOpt, args2) = takeTimeLimitsOption args1
      (cacheScopeOpt, args3) = takeCacheScopeOption args2
      (problemsOpt, args4) = takeProblemsOption args3
      (llmTrainOpt, args5) = takeLlmTrainOption args4
      (subsampleOpt, args6) = takeSubsampleOption args5
      (balanceOpt, args7) = takeBalanceOption args6
      (evalProblemsOpt, args8) = takeEvalProblemsOption args7
      (maxTestCasesOpt, args9) = takeMaxTestCasesOption args8
      (startDepthOpt, args0) = takeStartDepthOption args9
      cacheScope = maybe CachePerTimeLimit id cacheScopeOpt
      timeLimits = maybe [30000, 60000, 90000] id timeLimitsOpt
      maxTestCases = maybe 50 id maxTestCasesOpt
      saveSearchLogs = "--searchlog" `elem` args0
      oracleCandidates = "--oracle-candidates" `elem` args0
      oracleRules = "--oracle-rules" `elem` args0 || oracleCandidates
      -- Phase 5 costs a proof search per problem per time limit, which is not
      -- worth running while only the classifier is being measured.
      trainOnly = "--train-only" `elem` args0
      -- Trained on --llm-train and not searching JSeM: JSeM is unused.
      skipJSeM = llmTrainOpt /= Nothing && (trainOnly || evalProblemsOpt /= Nothing)
      includeFormation = "--include-formation" `elem` args0
      -- --sequential / --concurrent choose how wani runs independently of
      -- logging, so timings can be taken sequentially without the cost of
      -- writing a log. Neither given keeps wani's default.
      concurrency
        | "--sequential" `elem` args0 = Just False
        | "--concurrent" `elem` args0 = Just True
        | otherwise = Nothing
      args = filter (`notElem` ["--searchlog", "--sequential", "--concurrent",
                                "--train-only", "--include-formation", "--oracle-rules", "--oracle-candidates"]) args0

  when ("--sequential" `elem` args0 && "--concurrent" `elem` args0) $
    error "--sequential and --concurrent cannot be given together"
  -- A search log forces sequential execution, so --concurrent would be ignored.
  when (saveSearchLogs && concurrency == Just True) $
    error "--searchlog runs the search sequentially; it cannot be combined with --concurrent"

  -- コマンドライン引数のパース
  -- Usage: jsem-train-eval-exe [--reuse <dir>] [--timelimits <ms,...>] [--cachescope <problem|timelimit>] [--searchlog] [--sequential|--concurrent] jsemDataPath biDirectional embDim hiddenSize layers bias lr batchSize epochs maxDepth [threshold] [topK]
  let (jsemDataPath, bi, emb, h, l, bias, lr, steps, iter, maxDepth, threshold, topK) = case args of
        [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9] ->
          ( a0                    -- JSeMProblemDataファイルパス
          , read a1 :: Bool       -- 双方向LSTM
          , read a2 :: Int        -- 埋め込み次元
          , read a3 :: Int        -- 隠れ層サイズ
          , read a4 :: Int        -- LSTM層数
          , read a5 :: Bool       -- バイアス
          , read a6 :: Float      -- 学習率
          , read a7 :: Int        -- バッチサイズ
          , read a8 :: Int        -- エポック数
          , read a9 :: Int        -- maxDepth
          , Nothing               -- threshold (optional)
          , Nothing               -- topK (optional)
          )
        [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10] ->
          ( a0                    -- JSeMProblemDataファイルパス
          , read a1 :: Bool       -- 双方向LSTM
          , read a2 :: Int        -- 埋め込み次元
          , read a3 :: Int        -- 隠れ層サイズ
          , read a4 :: Int        -- LSTM層数
          , read a5 :: Bool       -- バイアス
          , read a6 :: Float      -- 学習率
          , read a7 :: Int        -- バッチサイズ
          , read a8 :: Int        -- エポック数
          , read a9 :: Int        -- maxDepth
          , Just (read a10 :: Int) -- threshold (optional)
          , Nothing               -- topK (optional)
          )
        [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] ->
          ( a0                    -- JSeMProblemDataファイルパス
          , read a1 :: Bool       -- 双方向LSTM
          , read a2 :: Int        -- 埋め込み次元
          , read a3 :: Int        -- 隠れ層サイズ
          , read a4 :: Int        -- LSTM層数
          , read a5 :: Bool       -- バイアス
          , read a6 :: Float      -- 学習率
          , read a7 :: Int        -- バッチサイズ
          , read a8 :: Int        -- エポック数
          , read a9 :: Int        -- maxDepth
          , Just (read a10 :: Int) -- threshold (optional)
          , Just (read a11 :: Int) -- topK (optional)
          )
        _ -> error $ unlines
          [ "Usage: jsem-train-eval-exe [--reuse <dir>] [--timelimits <ms,...>] [--cachescope <problem|timelimit>] [--searchlog] [--sequential|--concurrent] jsemDataPath biDirectional embDim hiddenSize layers bias lr batchSize epochs maxDepth [threshold] [topK]"
          , ""
          , "Example: jsem-train-eval-exe jsemProblemData.bin False 256 256 1 False 5.0e-4 32 10 9"
          , "Example (with topK and threshold): jsem-train-eval-exe jsemProblemData.bin False 256 256 1 False 5.0e-4 32 10 9 2000 5"
          , ""
          , "Arguments:"
          , "  jsemDataPath  : String - Path to JSeMProblemData binary file (created by collectTypeCheckTrees-exe)"
          , "                           Not read with --llm-train and --train-only; pass - there"
          , "  biDirectional : Bool   - Use bidirectional LSTM"
          , "  embDim        : Int    - Embedding dimension"
          , "  hiddenSize    : Int    - Hidden layer size"
          , "  layers        : Int    - Number of LSTM layers"
          , "  bias          : Bool   - Use bias"
          , "  lr            : Float  - Learning rate"
          , "  batchSize     : Int    - Batch size"
          , "  epochs        : Int    - Number of epochs"
          , "  maxDepth      : Int    - Max proof search depth"
          , "  threshold     : Int    - Optional cap per label for training (omit for no cap)"
          , "  topK          : Int    - Number of top rules to consider"
          , ""
          , "Options:"
          , "  --reuse <dir> : Evaluate the model, word map and test cases in <dir> instead of training\n                  (with --train-only: classify the test subset of --llm-train and stop)"
          , "  --llm-train <train.bin,valid.bin,test.bin> : Train on these three subsets instead of splitting jsemDataPath"
          , "  --subsample <rate>    : Keep this share of each rule's training pairs (for a learning curve)"
          , "  --balance <min>,<max> : Cut each rule's training pairs to <max> and repeat them up to <min>"
          , "  --include-formation   : Keep the formation rules as labels (they are dropped by default)"
          , "  --train-only          : Stop after training and classification; skip the proof search"
          , "  --eval-problems <f>   : Run the proof search on the problems in <f> (e.g. the test.bin of --llm-train) instead of JSeM"
          , "  --maxtestcases <n>    : Problems to evaluate in the proof search (default: 50)"
          , "  --timelimits <ms,...> : Time limits to evaluate, comma separated (default: 30000,60000,90000)"
          , "  --cachescope <s>      : Lifetime of the NeuralWani prediction cache: problem or timelimit (default: timelimit)"
          , "  --problems <id,...>   : Evaluate only these JSeM ids, keeping their test case numbers (default: all)"
          , "  --searchlog   : Write each search's events to eval_T*/searchLogs/*.jsonl (forces sequential search)"
          , "  --sequential  : Run wani sequentially (use this for timings comparable with --searchlog runs)"
          , "  --concurrent  : Run wani concurrently"
          , "  --oracle-rules : In place of the model, put first the rule each problem's own proof used"
          , "  --oracle-candidates : As --oracle-rules, and also put first the candidates building that proof's term"
          , "  --start-depth <n> : Both provers start iterative deepening at depth n (n = maxDepth: one depth-first search)"
          ]

  -- wani searches at the start depth before checking it against the maximum.
  forM_ startDepthOpt $ \n -> when (n < 1 || n > maxDepth) $
    error "--start-depth must be between 1 and maxDepth"
  
  putStrLn "=== JSeM Train & Evaluate ==="
  putStrLn ""
  
  -- ============================================
  -- Phase 1: JSeMProblemDataの読み込み
  -- ============================================
  putStrLn "=== Phase 1: Loading JSeMProblemData ==="
  allProblems <- if skipJSeM
    then do
      putStrLn "Skipped: --llm-train with --train-only or --eval-problems never uses JSeM"
      return []
    else do
      putStrLn $ "Loading from: " ++ jsemDataPath
      -- ディレクトリかファイルかを判定
      isDir <- doesDirectoryExist jsemDataPath
      putStrLn $ if isDir
        then "Detected directory: loading per-file data..."
        else "Detected file: loading all-in-one data..."
      loadJSeMProblemsFromFile jsemDataPath
  
  putStrLn $ "Loaded " ++ show (length allProblems) ++ " JSeM problems"
  let loadedJSeMCount = Set.size $ Set.fromList $ map jspJsemId allProblems
  putStrLn $ "Loaded JSeM count (unique ID): " ++ show loadedJSeMCount

  -- 推論問題を持つ問題のみ抽出
  let problemsWithQuery = filter (not . null . jspInferenceQuery) allProblems
  putStrLn $ "Problems with inference query: " ++ show (length problemsWithQuery)

  -- The proof search runs on these instead of JSeM, e.g. on the generated
  -- test subset, where the classifier is judged on what it was trained for.
  searchProblems <- case evalProblemsOpt of
    Nothing -> return problemsWithQuery
    Just path -> do
      loaded <- filter (not . null . jspInferenceQuery) <$> loadJSeMProblemsFromFile path
      putStrLn $ "Proof-search problems from " ++ path ++ ": " ++ show (length loaded)
      return loaded
  
  -- ============================================
  -- Phase 2: データの前処理と分割
  -- ============================================
  putStrLn ""
  putStrLn "=== Phase 2: Preprocessing and Splitting Data ==="
  
  let delimiterToken = Eo
      isIncludeF = includeFormation
      isOnlyBackwardRules = True
  
  -- JSeM問題単位で分割（分類モデル学習元 / 証明探索評価用）
  -- With an external training set the classifier never sees JSeM, so none of
  -- it has to be held out of the proof search evaluation.
  (modelSourceProblems, heldOutProblems) <- case llmTrainOpt of
    Just _ -> return ([], problemsWithQuery)
    Nothing -> splitJSeMProblems problemsWithQuery
  let proofSearchTestProblems = maybe heldOutProblems (const searchProblems) evalProblemsOpt
  putStrLn $ "Model-source problems (for classification train/valid/test): " ++ show (length modelSourceProblems)
  putStrLn $ "Proof-search test problems (for NeuralWani eval): " ++ show (length proofSearchTestProblems)

  let modelSourceJudgmentRules = concatMap jspJudgmentRules modelSourceProblems
  putStrLn $ "Model-source judgment-rule pairs: " ++ show (length modelSourceJudgmentRules)

  -- フィルタリング（train+validのみ使用）
  let backwardDataset = if isOnlyBackwardRules
        then filter (\(_, rule) -> elem rule backwardRules) modelSourceJudgmentRules
        else modelSourceJudgmentRules
      filteredDataset = if isIncludeF
                then backwardDataset
                else filter (\(_, rule) -> rule `notElem` formationRules) backwardDataset
      -- (Judgment, RuleLabel) のペアに変換
      dataset = mapMaybe (\(judgment, dttRule) -> 
                  case dttruleToRuleLabel dttRule of
                    Just ruleLabel -> Just (judgment, ruleLabel)
                    Nothing -> Nothing) filteredDataset
      -- トークン列に変換
      constructorData = map (\(judgment, _) -> splitJudgment judgment delimiterToken) dataset
      ruleList = map snd dataset
  
  putStrLn $ "Filtered to " ++ show (length dataset) ++ " pairs (backward rules only)"
  
  -- 規則の出現回数をカウントして表示
  let countedRules = countRule ruleList
  putStrLn $ "Rule distribution: " ++ show countedRules
  
  -- 学習データ（Token, RuleLabel）を分割
  -- With --llm-train the three subsets are read as they are: they were split
  -- over whole problems, so that pairs of one proof tree stay in one subset.
  (trainData, validData, testData) <- case llmTrainOpt of
    Nothing -> do
      splitedData <- splitByLabel (zip constructorData ruleList)
      smoothData splitedData threshold
    Just (trainPath, validPath, testPath) -> do
      putStrLn "Externally split data given (--llm-train); the JSeM split and threshold are unused"
      let loadSubset name path = do
            problems <- loadJSeMProblemsFromFile path
            let pairs = toTokenRulePairs delimiterToken isIncludeF problems
            putStrLn $ "  " ++ name ++ ": " ++ show (length problems) ++ " problems, "
                       ++ show (length pairs) ++ " pairs from " ++ path
            putStrLn $ "    rule distribution: " ++ show (countRule (map snd pairs))
            return pairs
      (,,) <$> loadSubset "train" trainPath
           <*> loadSubset "valid" validPath
           <*> loadSubset "test"  testPath
  
  putStrLn $ "Training data (judgment-rule pairs): " ++ show (length trainData)
  putStrLn $ "Validation data (judgment-rule pairs): " ++ show (length validData)
  putStrLn $ "Test data (judgment-rule pairs): " ++ show (length testData)

  trainDataShaped <- shapeTrainData subsampleOpt balanceOpt trainData
  when (subsampleOpt /= Nothing || balanceOpt /= Nothing) $ do
    putStrLn $ "Training data after shaping: " ++ show (length trainDataShaped)
    putStrLn $ "Rule distribution: " ++ show (countRule (map snd trainDataShaped))
  
  -- ============================================
  -- Model settings and output directory (needed by both paths)
  -- ============================================
  let device = Device CUDA 0
      biDirectional = bi
      embDim = emb
      numOfLayers = l
      hiddenSize = h
      hasBias = bias
      vocabSize = length allTokens
      projSize = Nothing
      numOfRules = length (enumFrom minBound :: [BR.RuleLabel])
      hyperParams = HypParams device biDirectional embDim hasBias projSize vocabSize numOfLayers hiddenSize numOfRules
      learningRate = toDevice device (asTensor (lr :: Float))
      numberOfBatch = steps

  codeInfo <- readCodeInfo
  currentTime <- getZonedTime
  let timeString = Time.formatTime Time.defaultTimeLocale "%Y-%m-%d_%H-%M-%S" (zonedTimeToLocalTime currentTime)
      -- The data source names the tree: a run on an external split and a run
      -- on JSeM differ in what was learned, not in a hyperparameter.
      (dataTag, dataLabel) = maybe ("jsem", "JSeM") (const ("llm", "LLM")) llmTrainOpt
      folderName = dataTag ++ "_bi" ++ show biDirectional ++ "_s" ++ show numberOfBatch ++
                   "_lr" ++ show (asValue learningRate :: Float) ++ "_i" ++ show embDim ++
                   "_h" ++ show hiddenSize ++ "_layer" ++ show numOfLayers
      baseFolderPath = (dataTag ++ "Results") </> folderName </> timeString
      -- The cache scope and allProof are part of the name: they change what
      -- is measured, and runs differing in them are otherwise indistinguishable.
      allProofName = if WB.allProof WB.statusDef then "" else "_allproof-false"
      -- Logging slows the search down, so these timings must not be read as measurements.
      searchLogName = if saveSearchLogs then "_searchlog" else ""
      oracleName
        | oracleCandidates = "_oracle-candidates"
        | oracleRules = "_oracle-rules"
        | otherwise = ""
      startDepthName = maybe "" (\d -> "_start-depth" ++ show d) startDepthOpt
      topKDirName = (case topK of
        Nothing -> "topk_nothing"
        Just k -> "topk_" ++ show k) ++ "_cache-" ++ showCacheScope cacheScope ++ allProofName ++ searchLogName ++ oracleName ++ startDepthName
      newFolderPath = baseFolderPath </> topKDirName

  createDirectoryIfMissing True newFolderPath


  -- Record what produced this directory. Without it the hyperparameters can
  -- only be guessed back from the directory name, which does not carry bias,
  -- epochs or threshold, and nothing records which model was evaluated.
  let jstr :: String -> String
      jstr s = "\"" ++ concatMap (\c -> if c `elem` ['"', '\\'] then ['\\', c] else [c]) s ++ "\""
      jbool b = if b then "true" else "false"
      jmaybe = maybe "null" show
      configJson = unlines
        [ "{"
        , "  " ++ jstr "reusedModel"   ++ ": " ++ maybe "null" jstr reuseDir ++ ","
        , "  " ++ jstr "jsemDataPath"  ++ ": " ++ jstr jsemDataPath ++ ","
        , "  " ++ jstr "llmTrain"      ++ ": " ++ maybe "null" (\(tr, va, te) -> "[" ++ List.intercalate "," (map jstr [tr, va, te]) ++ "]") llmTrainOpt ++ ","
        , "  " ++ jstr "biDirectional" ++ ": " ++ (if bi then "true" else "false") ++ ","
        , "  " ++ jstr "embDim"        ++ ": " ++ show emb ++ ","
        , "  " ++ jstr "hiddenSize"    ++ ": " ++ show h ++ ","
        , "  " ++ jstr "layers"        ++ ": " ++ show l ++ ","
        , "  " ++ jstr "bias"          ++ ": " ++ (if bias then "true" else "false") ++ ","
        , "  " ++ jstr "lr"            ++ ": " ++ show lr ++ ","
        , "  " ++ jstr "batchSize"     ++ ": " ++ show steps ++ ","
        , "  " ++ jstr "epochs"        ++ ": " ++ show iter ++ ","
        , "  " ++ jstr "maxDepth"      ++ ": " ++ show maxDepth ++ ","
        , "  " ++ jstr "threshold"     ++ ": " ++ jmaybe threshold ++ ","
        , "  " ++ jstr "subsample"     ++ ": " ++ maybe "null" show subsampleOpt ++ ","
        , "  " ++ jstr "balance"       ++ ": " ++ maybe "null" (\(lo, hi) -> "[" ++ show lo ++ "," ++ show hi ++ "]") balanceOpt ++ ","
        , "  " ++ jstr "includeFormation" ++ ": " ++ jbool includeFormation ++ ","
        , "  " ++ jstr "trainOnly"     ++ ": " ++ jbool trainOnly ++ ","
        , "  " ++ jstr "maxTestCases"  ++ ": " ++ show maxTestCases ++ ","
        , "  " ++ jstr "topK"          ++ ": " ++ jmaybe topK ++ ","
        , "  " ++ jstr "timeLimits"    ++ ": " ++ show timeLimits ++ ","
        , "  " ++ jstr "cacheScope"    ++ ": " ++ jstr (showCacheScope cacheScope) ++ ","
        , "  " ++ jstr "problems"      ++ ": " ++ maybe "null" (\ps -> "[" ++ List.intercalate "," (map jstr ps) ++ "]") problemsOpt ++ ","
        , "  " ++ jstr "searchLog"     ++ ": " ++ (if saveSearchLogs then "true" else "false") ++ ","
        , "  " ++ jstr "concurrent"    ++ ": " ++ maybe "null" (\c -> if c then "true" else "false") concurrency ++ ","
        , "  " ++ jstr "allProofAtRoot" ++ ": " ++ jbool (WB.allProof WB.statusDef) ++ ","
        , "  " ++ jstr "code"          ++ ": {"
        , "    " ++ jstr "branch"             ++ ": " ++ jstr (codeBranch codeInfo) ++ ","
        , "    " ++ jstr "commit"             ++ ": " ++ jstr (codeCommit codeInfo) ++ ","
        , "    " ++ jstr "commitSubject"      ++ ": " ++ jstr (codeSubject codeInfo) ++ ","
        , "    " ++ jstr "uncommittedChanges" ++ ": " ++ jbool (codeUncommitted codeInfo)
        , "  },"
        , "  " ++ jstr "runAt"         ++ ": " ++ jstr timeString
        , "}"
        ]
  writeFile (newFolderPath </> "config.json") configJson
  putStrLn $ "Run config saved to: " ++ (newFolderPath </> "config.json")
  -- With --reuse the model is taken from an earlier run, so training and
  -- saving are skipped and only the proof search evaluation is redone.
  modelFileName <- case reuseDir of
    Just d -> do
      putStrLn ""
      putStrLn "=== Phase 3-4: Skipped (reusing an existing model) ==="
      putStrLn $ "Reusing model from: " ++ d
      return (d </> "seq-class.model")
    Nothing -> do
      -- ============================================
      -- Phase 3: Training the model
      -- ============================================
      putStrLn ""
      putStrLn "=== Phase 3: Training Model ==="

      putStrLn $ "HyperParams: " ++ show hyperParams
      putStrLn $ "Learning rate: " ++ show lr
      putStrLn $ "Batch size: " ++ show numberOfBatch
      putStrLn $ "Epochs: " ++ show iter

      startTime <- Time.getCurrentTime
      putStrLn $ "Training started at: " ++ show startTime

      (trainedModel, lossesPair) <- trainModel device hyperParams trainDataShaped validData biDirectional iter numberOfBatch learningRate

      endTime <- Time.getCurrentTime
      let trainingDuration = Time.diffUTCTime endTime startTime
      putStrLn $ "Training finished at: " ++ show endTime
      putStrLn $ "Total training time: " ++ show trainingDuration
      -- ============================================
      -- Phase 4: モデルの保存
      -- ============================================
      putStrLn ""
      putStrLn "=== Phase 4: Saving Model ==="


      let modelFileName = newFolderPath </> "seq-class.model"
          graphFileName = newFolderPath </> "graph-seq-class.png"
          (losses, validLosses) = unzip lossesPair
          learningCurveTitle = dataLabel ++ ": bi=" ++ show biDirectional ++ " h=" ++ show hiddenSize

      saveParams trainedModel modelFileName
      drawLearningCurve graphFileName learningCurveTitle [("training", reverse losses), ("validation", reverse validLosses)]

      putStrLn $ "Model saved to: " ++ modelFileName
      putStrLn $ "Learning curve saved to: " ++ graphFileName

      -- 以降の成果物保存場所の案内
      putStrLn $ "Proof trees will be saved under: " ++ (newFolderPath </> "proofTrees")
      putStrLn $ "Queries will be saved under:     " ++ (newFolderPath </> "queries")

      -- テストデータに対する予測評価（分類精度）
      -- The validation report is what hyperparameters are chosen on; the test
      -- report is written too but is not to be read while choosing.
      validResult <- evaluateModel device trainedModel validData biDirectional
      saveEvaluationReport newFolderPath "-valid" validResult allLabels
      putStrLn $ "Validation Accuracy: " ++ show (erAccuracy validResult)
      evalResult <- evaluateModel device trainedModel testData biDirectional
      saveEvaluationReport newFolderPath "" evalResult allLabels
      putStrLn $ "Classification Accuracy: " ++ show (erAccuracy evalResult)
      return modelFileName
  
  -- A reused model was not scored in this run, so with --train-only the
  -- classification on the test subset is all there is to do.
  when (trainOnly && reuseDir /= Nothing) $ do
    putStrLn ""
    putStrLn "=== Classification of the reused model on the test subset ==="
    emptyModel <- sample hyperParams
    reusedModel <- loadParams emptyModel modelFileName
    testResult <- evaluateModel device reusedModel testData biDirectional
    saveEvaluationReport newFolderPath "-test" testResult allLabels
    putStrLn $ "Test Accuracy: " ++ show (erAccuracy testResult)

  when trainOnly $ do
    putStrLn ""
    putStrLn "=== Phase 5: Skipped (--train-only) ==="
    putStrLn $ "All results saved to: " ++ newFolderPath
    exitSuccess

  -- ============================================
  -- Phase 5: 証明探索による速度評価（時間制限 30000/60000/90000 を試す）
  -- ============================================
  putStrLn ""
  putStrLn "=== Phase 5: Proof Search Speed Evaluation ==="

  -- モデルを一度ロード（各ループでNeuralWani関数は再構築）
  putStrLn "Loading saved model..."
  emptyModel <- sample hyperParams
  loadedModel <- loadParams emptyModel modelFileName
  putStrLn "Model loaded successfully."

  -- テスト問題に対して証明探索を実行（クエリと証明木も保存）

  -- Reuse the very test cases of the run being reused, otherwise the
  -- freshly shuffled split would not be comparable with it.
  -- --eval-problems names the problems to search, so they win over the saved ones.
  testCases <- case (evalProblemsOpt, reuseDir) of
    (Just _, _) -> return $ take maxTestCases proofSearchTestProblems
    (Nothing, Nothing) -> return $ take maxTestCases proofSearchTestProblems
    (Nothing, Just d) -> do
      let f = d </> "testCases.bin"
      e <- decode <$> B.readFile f
      case e of
        Left err -> error $ "Failed to decode " ++ f ++ ": " ++ show err
        Right tcs -> do
          putStrLn $ "Test cases loaded from: " ++ f
          return tcs

  let testCasesFileName = newFolderPath </> "testCases.bin"
  B.writeFile testCasesFileName (encode testCases)
  putStrLn $ "Test cases saved to: " ++ testCasesFileName

  let newNeuralWani = buildNeuralWani device loadedModel biDirectional topK delimiterToken
  putStrLn $ "NeuralWani cache scope: " ++ showCacheScope cacheScope

  forM_ timeLimits $ \timeLimit -> do
    putStrLn ""
    putStrLn $ "--- Time limit: " ++ show timeLimit ++ " ms ---"
    
    -- 各時間制限ごとに新しいNeuralWani関数を構築（キャッシュをリセット）
    timeLimitNeuralWani <- newNeuralWani

    let proverConfig = ProverConfig
          { cfgMaxDepth = maxDepth
          , cfgMaxTime = timeLimit
          , cfgConcurrent = concurrency
          , cfgStartDepth = startDepthOpt
          , cfgCacheScope = cacheScope
          , cfgCode = codeInfo
          }
        evalOutputDir = newFolderPath </> ("eval_T" ++ show timeLimit)

    createDirectoryIfMissing True newFolderPath
    createDirectoryIfMissing True evalOutputDir
    putStrLn $ "Prover config: maxDepth=" ++ show maxDepth ++ ", maxTime=" ++ show timeLimit
    -- Numbers stay those of the full list: whether Normal or NeuralWani runs
    -- first depends on them, as do the output file names.
    let selectedCases = filter (\(_, problem) -> maybe True (jspJsemId problem `elem`) problemsOpt) (zip [1..] testCases)
    putStrLn $ "Running " ++ show (length selectedCases) ++ " test cases..."
    putStrLn ""

    evalResults <- forM selectedCases $ \(idx :: Int, problem) -> do
      putStr $ "Test " ++ show idx ++ " [" ++ jspJsemId problem ++ "]... "
      let mSearchLogDir = if saveSearchLogs then Just (evalOutputDir </> "searchLogs") else Nothing
      (neuralWaniFunc, readOracleCounts) <- if oracleRules
        then fmap Just <$> buildOracleRules problem
        else (\f -> (f, Nothing)) <$> (if cacheScope == CachePerProblem then newNeuralWani else return timeLimitNeuralWani)
      (rankCandidates, readCandidateCounts) <- if oracleCandidates
        then (\(rank, readCounts) -> (Just rank, Just readCounts)) <$> buildOracleCandidates problem
        else return (Nothing, Nothing)
      result <- try $ evaluateOneProblem proverConfig neuralWaniFunc rankCandidates evalOutputDir mSearchLogDir idx problem
      ruleCounts <- maybe (return "") (fmap (\(hits, misses) -> printf ", oracle applied %d/%d" hits (hits + misses))) readOracleCounts
      candidateCounts <- maybe (return "") (fmap (\(none, zero, one, several) ->
        printf " (candidates: no proof goal %d, none %d, one %d, several %d)" none zero one several)) readCandidateCounts
      let oracleCounts = ruleCounts ++ candidateCounts
      case result of
        Right (Just r) -> do
          putStrLn $ "Normal: " ++ TL.unpack (formatTimeNominal (pseNormalTime r)) ++
                     " (" ++ (if pseNormalSuccess r then "OK" else "FAIL") ++ ")" ++
                     ", Neural: " ++ TL.unpack (formatTimeNominal (pseNeuralTime r)) ++
                     " (" ++ (if pseNeuralSuccess r then "OK" else "FAIL") ++ ")" ++ oracleCounts
          return $ Just r
        Right Nothing -> do
          putStrLn "SKIP (no inference query)"
          return Nothing
        Left (e :: SomeException) -> do
          putStrLn $ "ERROR: " ++ show e
          return Nothing

    let successfulResults = catMaybes evalResults

    -- サマリーを表示
    printEvalSummary successfulResults

    -- レポートをファイルに保存
    saveProofSearchReport evalOutputDir proverConfig successfulResults
    saveResultsTsv evalOutputDir timeLimit successfulResults

    -- TeXレポートを出力（evaluate/Main.hs を参考に構成）
    let sessionId = "D" ++ show (cfgMaxDepth proverConfig) ++ "T" ++ show (cfgMaxTime proverConfig) ++ "_" ++ timeString
    writeTexReportJSeM evalOutputDir proverConfig sessionId successfulResults
  
  putStrLn ""
  putStrLn "=== Done ==="
  putStrLn $ "All results saved to: " ++ newFolderPath
