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

import Control.Monad (forM, forM_, join, unless, when)
import Control.DeepSeq (rnf)
import Data.Char (isAlphaNum)
import Control.Exception (evaluate, try, SomeException)
import System.Random.Shuffle (shuffleM)
import System.Directory (createDirectoryIfMissing, doesDirectoryExist, doesFileExist, listDirectory)
import System.Process (readProcess)
import System.Timeout (timeout)
import System.FilePath ((</>))
import qualified Data.Text.Lazy as TL     --text
import qualified Data.Text.Lazy.IO as TL  --text
import Data.Time.LocalTime (getZonedTime, zonedTimeToLocalTime)
import Data.Time.Clock (getCurrentTime, diffUTCTime, NominalDiffTime)
import qualified Data.Time as Time
import qualified Data.ByteString as B     --bytestring
import qualified Data.ByteString.Char8 as BC
import Data.Store (Store, encode, decode)
import qualified GHC.Generics as G
import Data.Ord (Down(..))
import qualified Data.Map.Strict as Map
import qualified Data.Set as Set
import qualified Data.List as List
import qualified Data.List.Split as List
import System.Environment (getArgs)
import System.Mem (performGC, performMajorGC)
import Text.Printf (printf)
import qualified ListT
import qualified Interface.Tree as I
import qualified Interface.Text as IText
import Data.Maybe (mapMaybe, catMaybes, fromMaybe)
import Data.IORef (newIORef, readIORef, modifyIORef')
import System.IO.Unsafe (unsafePerformIO)

import qualified DTS.QueryTypes as QT
import qualified DTS.DTTdeBruijn as DTT
import qualified DTS.Prover.Wani.BackwardRules as BR
import qualified DTS.Prover.Wani.Prove as Prove
import qualified DTS.Prover.Wani.WaniBase as WB
import qualified DTS.Prover.Wani.SearchLog as SL
import qualified DTS.DTTdeBruijn as DdB
import qualified DTS.DTTwithName as N
import qualified DTS.UDTTdeBruijn as UDTT
import qualified DTS.TypeChecker as TC
import qualified LlmTerm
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
import DTS.Prover.NeuralWani.SplitJudgment (Token(..), getConstantSymbolsFromJudgment, 
                                            getFrequentConstantSymbols, splitJudgment, DelimiterToken(..), 
                                            dttruleToRuleLabel, buildWordMap, WordMap)
import DTS.Prover.NeuralWani.Forward (HypParams(..), Params(..), forward, predictRule)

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
  { pseJsemId          :: String            -- ^ JSeM ID
  , pseNormalTime      :: NominalDiffTime   -- ^ NormalProverの時間
  , pseNeuralTime      :: NominalDiffTime   -- ^ NeuralWaniProverの時間
  , pseNormalSuccess   :: Bool              -- ^ NormalProverで証明成功したか
  , pseNeuralSuccess   :: Bool              -- ^ NeuralWaniProverで証明成功したか
  } deriving (Show)

-- | Proverの設定
data ProverConfig = ProverConfig
  { cfgMaxDepth     :: Int
  , cfgMaxTime      :: Int
  } deriving (Show)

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
           -> Bool -> Int -> Int -> Tensor -> [TL.Text] 
           -> IO (Params, [(Float, Float)], [TL.Text])
trainModel device hyperParams trainData validData biDirectional iter numberOfBatch learningRate frequentWords = do
  initModel <- sample hyperParams
  let optimizer = mkAdam 0 0.9 0.999 (flattenParameters initModel)

  ((trainedModel), lossesPair) <- mapAccumM [1..iter] (initModel) $ \epoc (model) -> do
    shuffledTrainData <- shuffleM trainData
    let batchedTrainData = List.chunksOf numberOfBatch shuffledTrainData
        batchedTrainData' = if length (last batchedTrainData) < numberOfBatch
                          then init batchedTrainData
                          else batchedTrainData

    ((trainedModel', _), lossPair) <- mapAccumM batchedTrainData' (model, 0 :: Int) $ \dataList (mdl, i) -> do
      performGC
      (sumLoss', losses) <- mapAccumM dataList (0 :: Tensor) $ \dat (accumulatedLoss) -> do
        let output' = forward device mdl (fst dat) biDirectional
        performGC
        let groundTruthIndex = toDevice device (asTensor [(fromEnum $ snd dat) :: Int])
            loss = nllLoss' groundTruthIndex output'
            lossValue = (asValue loss) :: Float
            sumLoss = accumulatedLoss + loss
        return (sumLoss, lossValue)

      (newModel, _) <- update mdl optimizer sumLoss' learningRate
      performGC

      validLosses <- forM validData $ \dataPoint -> do
        let validOutput' = forward device mdl (fst dataPoint) biDirectional
        performGC
        let groundTruthIndex' = toDevice device (asTensor [(fromEnum $ snd dataPoint) :: Int])
            validLossValue = (asValue (nllLoss' groundTruthIndex' validOutput')) :: Float
        return validLossValue

      let validLoss = sum validLosses / fromIntegral (length validLosses)
          trainLoss = sum losses / fromIntegral (length losses)
      print $ "epoch " ++ show epoc ++ " i " ++ show i ++ " trainingLoss " ++ show trainLoss ++ " validLoss " ++ show validLoss
      return ((newModel, i + 1), (trainLoss, validLoss))

    let (trainLoss', validLoss') = unzip lossPair
        avgTrainLoss = sum trainLoss' / fromIntegral (length trainLoss')
        avgValidLoss = sum validLoss' / fromIntegral (length validLoss')
    putStrLn $ "epoch " ++ show epoc ++ " avgTrainLoss " ++ show avgTrainLoss ++ " avgValidLoss " ++ show avgValidLoss
    putStrLn "----------------"

    return (trainedModel', (avgTrainLoss, avgValidLoss))

  return (trainedModel, lossesPair, frequentWords)

-- ============================================
-- 評価関連の関数
-- ============================================

-- | テストデータに対する予測と評価
evaluateModel :: Device -> Params -> [([Token], BR.RuleLabel)] -> Bool -> IO EvaluationResult
evaluateModel device model testData biDirectional = do
  results <- forM testData $ \(tokens, groundTruthLabel) -> do
    let output' = forward device model tokens biDirectional
        groundTruthIndex = toDevice device (asTensor [(fromEnum groundTruthLabel) :: Int])
        predictedClassIndex = argmax (Dim 1) KeepDim output'
        isCorrect = groundTruthIndex == predictedClassIndex
        predictedLabel = toEnum (asValue predictedClassIndex :: Int) :: BR.RuleLabel
    return (predictedLabel, groundTruthLabel, isCorrect)
  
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
saveEvaluationReport :: FilePath -> EvaluationResult -> [BR.RuleLabel] -> IO ()
saveEvaluationReport outputDir result labels = do
  let classificationReportFile = outputDir </> "classification-report.txt"
      confusionMatrixFile = outputDir </> "confusion-matrix.png"
  
  TL.writeFile classificationReportFile (erClassificationReport result)
  putStrLn $ "Classification report saved to: " ++ classificationReportFile
  
  drawConfusionMatrix confusionMatrixFile (length labels) (erPredictions result)
  putStrLn $ "Confusion matrix saved to: " ++ confusionMatrixFile
  
  putStrLn $ "Accuracy: " ++ show (erAccuracy result)

-- ============================================
-- 証明探索（評価）関連の関数
-- ============================================

-- | Writes a finished search log as the four payloads Express serves under
-- /searchlog, so the visualisation can render the very search that was
-- measured instead of re-running it.
saveSearchLog :: FilePath -> String -> SL.SearchLog -> IO ()
saveSearchLog dir name sl = do
  createDirectoryIfMissing True dir
  events <- SL.getEvents sl
  let tree = SL.buildSearchTree events
      value = Aeson.object
        [ "tree" .= Aeson.object
            [ "roots" .= tree
            , "totalEvents" .= length events
            , "maxDepth" .= (if null events then 0 else maximum (map SL.evDepth events))
            ]
        , "stats" .= Aeson.object
            [ "rules" .= SL.computeRuleStats tree
            , "failures" .= SL.analyzeFailures events
            ]
        , "flame" .= SL.buildFlameGraph tree
        , "events" .= Aeson.object [ "events" .= events ]
        ]
  BL.writeFile (dir </> (name ++ ".json")) (Aeson.encode value)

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
buildNeuralWani :: Device -> Params -> WordMap -> Bool -> Maybe Int -> DelimiterToken 
                -> (WB.Goal -> [BR.RuleLabel] -> [BR.RuleLabel])
buildNeuralWani device model wordMap biDirectional topK delimiterToken = 
  let cacheRef = unsafePerformIO $ newIORef (Map.empty :: Map.Map DdB.Judgment [BR.RuleLabel])
  in \goal availableRuleLabels ->
    let maybeJudgment = WB.goal2NeuralWaniJudgement goal
    in case maybeJudgment of
      Just judgment ->
        let predictedRuleLabels = unsafePerformIO $ do
              cache <- readIORef cacheRef
              case Map.lookup judgment cache of
                Just cachedResult -> 
                  return cachedResult
                Nothing -> do
                  let result = predictRule device model judgment biDirectional topK wordMap delimiterToken
                  modifyIORef' cacheRef (Map.insert judgment result)
                  return result
            
            filteredRuleLabels = filter (`elem` availableRuleLabels) predictedRuleLabels
        in filteredRuleLabels
      Nothing -> availableRuleLabels

-- | 単一のJSeM問題に対して証明探索を実行し、時間を計測する
-- 実行順序を交互にすることで、ウォームアップ効果やキャッシュの影響を公平にする
evaluateOneProblem :: ProverConfig 
                   -> (WB.Goal -> [BR.RuleLabel] -> [BR.RuleLabel])  -- ^ NeuralWani関数
                   -> FilePath                                        -- ^ 出力ベースディレクトリ
                   -> Maybe FilePath                                  -- ^ 探索ログの保存先（Nothing なら記録しない）
                   -> Int                                             -- ^ テストケース番号
                   -> JSeMProblemData
                   -> IO (Maybe ProofSearchEvalResult)
evaluateOneProblem config neuralWaniFunc outputBaseDir searchLogDir idx problem =
  case jspInferenceQuery problem of
    Nothing -> return Nothing
    Just query -> do
      -- 共通データの強制評価 (Warm-up)
      evaluate $ rnf query
      
      -- Normal Proverの設定
      let normalSetting = QT.defaultProofSearchSetting {
                QT.maxDepth = Just (cfgMaxDepth config),
                QT.maxTime = Just (cfgMaxTime config)
                }
      
      -- NeuralWani Proverの設定
      let neuralSetting = QT.defaultProofSearchSetting {
                QT.maxDepth = Just (cfgMaxDepth config),
                QT.maxTime = Just (cfgMaxTime config),
                QT.neuralWani = Just neuralWaniFunc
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
            Just dir -> do
              sl <- SL.newSearchLog
              r <- act (Just sl)
              saveSearchLog dir (baseName ++ "_" ++ tag) sl
              return r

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
        { pseJsemId        = jspJsemId problem
        , pseNormalTime    = normalTime
        , pseNeuralTime    = neuralTime
        , pseNormalSuccess = normalSuccess
        , pseNeuralSuccess = neuralSuccess
        }

-- ============================================
-- レポート出力関連の関数
-- ============================================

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
        , "  maxTime: " ++ show (cfgMaxTime config)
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

-- ============================================
-- --prove-all: plain Wani over every problem
-- ============================================

-- | 'I.Tree' has no Store instance, so proofs are saved in this shape.
data ProofNode = ProofNode QT.DTTrule DTT.Judgment [ProofNode]
  deriving (G.Generic, Store)

toProofNode :: I.Tree QT.DTTrule DTT.Judgment -> ProofNode
toProofNode t = ProofNode (I.ruleName t) (I.node t) (map toProofNode (I.daughters t))

-- | Pre-order, the same order as extractJudgmentRules in collectTypeCheckTrees.
proofNodePairs :: ProofNode -> [(DTT.Judgment, QT.DTTrule)]
proofNodePairs (ProofNode r j ds) = (j, r) : concatMap proofNodePairs ds

data ProveAllRecord = ProveAllRecord
  { parJsemId    :: String
  , parQuery     :: DTT.ProofSearchQuery
  , parPosResult :: String               -- ^ OK / FAIL / TIMEOUT
  , parPosTime   :: Double
  , parNegResult :: Maybe String         -- ^ Nothing when the proposition was proved
  , parNegTime   :: Maybe Double
  , parPolarity  :: Maybe String         -- ^ "positive" or "negative" for the proof found
  , parProof     :: Maybe ProofNode
  , parTypeCheck :: String               -- ^ accepted / rejected / timeout / error / -
  , parUnknown   :: [String]             -- ^ constants in the proof term missing from the signature
  } deriving (G.Generic, Store)

termConstants :: DTT.Preterm -> [DTT.ConName]
termConstants t = case t of
  DTT.Con c          -> [c]
  DTT.Pi a b         -> go [a, b]
  DTT.Lam m          -> go [m]
  DTT.App m n        -> go [m, n]
  DTT.Not m          -> go [m]
  DTT.Sigma a b      -> go [a, b]
  DTT.Pair m n       -> go [m, n]
  DTT.Proj _ m       -> go [m]
  DTT.Disj a b       -> go [a, b]
  DTT.Iota _ m       -> go [m]
  DTT.Unpack p l m n -> go [p, l, m, n]
  DTT.Succ n         -> go [n]
  DTT.Natrec p n e f -> go [p, n, e, f]
  DTT.Eq a m n       -> go [a, m, n]
  DTT.Refl a m       -> go [a, m]
  DTT.Idpeel p e r   -> go [p, e, r]
  _                  -> []
  where go = concatMap termConstants

-- | The type checker throws its failure messages away (list-t's fail), so
-- only the outcome is reported; callers record the unknown constants instead.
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

-- | Wani resets its deadline at every depth and checks it only when entering
-- a goal, so one search can run for hours; this caps each search from outside.
-- Proofs found in the 30 s runs so far took at most about 31 s.
proveAllCapSeconds :: Int
proveAllCapSeconds = 600

proveWithCap :: QT.ProofSearchSetting -> DTT.ProofSearchQuery
             -> IO (String, [I.Tree QT.DTTrule DTT.Judgment], NominalDiffTime)
proveWithCap setting query = do
  start <- getCurrentTime
  r <- timeout (proveAllCapSeconds * 1000000) (runProveWithTree Nothing setting query)
  case r of
    Just (trees, t) -> return (if null trees then "FAIL" else "OK", trees, t)
    Nothing -> do
      end <- getCurrentTime
      return ("TIMEOUT", [], diffUTCTime end start)

proveAllOne :: QT.ProofSearchSetting -> FilePath -> String -> JSeMProblemData -> DTT.ProofSearchQuery -> IO ()
proveAllOne setting outDir baseName problem query@(DTT.ProofSearchQuery sig ctx goal) = do
  let negGoal = DTT.Pi goal DTT.Bot
  (posResult, posTrees, posTime) <- proveWithCap setting query
  (negResult, negTrees, negTime) <- if null posTrees
    then (\(r, ts, t) -> (Just r, ts, Just t)) <$> proveWithCap setting (DTT.ProofSearchQuery sig ctx negGoal)
    else return (Nothing, [], Nothing)
  writeProofTrees (outDir </> "proofTrees" </> "positive") baseName posTrees
  when (null posTrees) $ writeProofTrees (outDir </> "proofTrees" </> "negative") baseName negTrees
  let found = case (posTrees, negTrees) of
        (t:_, _) -> Just ("positive", goal, t)
        (_, t:_) -> Just ("negative", negGoal, t)
        _        -> Nothing
  (status, unknown) <- case found of
    Nothing -> return ("-", [])
    Just (polarity, g, t) -> do
      let term = DTT.trm (I.node t)
          unknown = List.nub [TL.unpack c | c <- termConstants term, c `notElem` map fst sig]
      s <- typeCheckProof (DTT.ProofSearchQuery sig ctx g) term
      unless (s == "accepted") $ do
        let dir = outDir </> "typecheck-rejected"
        createDirectoryIfMissing True dir
        TL.writeFile (dir </> (baseName ++ ".txt")) $ TL.unlines
          [ TL.pack ("JSeM ID: " ++ jspJsemId problem)
          , TL.pack ("Polarity: " ++ polarity)
          , TL.pack ("Type check: " ++ s)
          , TL.pack ("Constants missing from the signature: " ++ List.intercalate ", " unknown)
          , ""
          , IText.toText (DTT.Judgment sig ctx term g)
          ]
      return (s, unknown)
  let record = ProveAllRecord
        { parJsemId    = jspJsemId problem
        , parQuery     = query
        , parPosResult = posResult
        , parPosTime   = realToFrac posTime
        , parNegResult = negResult
        , parNegTime   = realToFrac <$> negTime
        , parPolarity  = (\(p, _, _) -> p) <$> found
        , parProof     = (\(_, _, t) -> toProofNode t) <$> found
        , parTypeCheck = status
        , parUnknown   = unknown
        }
  B.writeFile (outDir </> "records" </> (baseName ++ ".bin")) (encode record)
  -- The results line is written last: on a restart it marks the problem as done.
  appendFile (outDir </> "results.tsv") $ List.intercalate "\t"
    [ baseName, jspJsemId problem
    , posResult, printf "%.3f" (parPosTime record)
    , maybe "-" id negResult, maybe "-" (printf "%.3f") (parNegTime record)
    , status, List.intercalate "," unknown
    ] ++ "\n"
  putStrLn $ "pos " ++ posResult ++ " (" ++ printf "%.1f" (parPosTime record) ++ "s)"
    ++ maybe "" (\r -> ", neg " ++ r ++ " (" ++ maybe "" (printf "%.1f") (parNegTime record) ++ "s)") negResult
    ++ ", type check: " ++ status

-- | Collects every saved proof into JSeMProblemData so that the existing
-- training code can read Wani's proofs as it reads the type-check trees.
writeProveAllTrainingData :: FilePath -> IO ()
writeProveAllTrainingData outDir = do
  files <- List.sort <$> listDirectory (outDir </> "records")
  records <- forM files $ \f -> do
    bytes <- B.readFile (outDir </> "records" </> f)
    case decode bytes of
      Left err -> error $ "Failed to decode " ++ f ++ ": " ++ show err
      Right r -> return (r :: ProveAllRecord)
  let training = [ JSeMProblemData (parJsemId r) (proofNodePairs p) (Just (parQuery r))
                 | r <- records, Just p <- [parProof r] ]
      count p = length (filter p records)
  B.writeFile (outDir </> "training.bin") (encode training)
  putStrLn ""
  putStrLn $ "Problems:          " ++ show (length records)
  putStrLn $ "Proved:            " ++ show (count ((== Just "positive") . parPolarity))
  putStrLn $ "Negation proved:   " ++ show (count ((== Just "negative") . parPolarity))
  putStrLn $ "Timed out (pos / neg): " ++ show (count ((== "TIMEOUT") . parPosResult))
    ++ " / " ++ show (count ((== Just "TIMEOUT") . parNegResult))
  putStrLn $ "Type check accepted / rejected / other: "
    ++ show (count ((== "accepted") . parTypeCheck)) ++ " / "
    ++ show (count ((== "rejected") . parTypeCheck)) ++ " / "
    ++ show (count (\r -> parTypeCheck r `notElem` ["accepted", "rejected", "-"]))
  putStrLn $ "Training data:     " ++ (outDir </> "training.bin")
    ++ " (" ++ show (sum (map (length . jspJudgmentRules) training)) ++ " pairs)"

proveAllMain :: [String] -> IO ()
proveAllMain args = case args of
  [jsemDataPath, depthStr, timeStr, outDir] -> do
    let maxDepth = read depthStr :: Int
        maxTime = read timeStr :: Int
        setting = QT.defaultProofSearchSetting { QT.maxDepth = Just maxDepth, QT.maxTime = Just maxTime }
        resultsFile = outDir </> "results.tsv"
    createDirectoryIfMissing True (outDir </> "records")
    commit <- either (\(_ :: SomeException) -> "unknown") (takeWhile (/= '\n'))
                <$> try (readProcess "git" ["rev-parse", "HEAD"] "")
    now <- getZonedTime
    -- A long run may be restarted on a different commit, so every start is kept.
    appendFile (outDir </> "starts.log") $
      show now ++ "\tcommit " ++ commit ++ "\tmaxDepth " ++ show maxDepth ++ "\tmaxTime " ++ show maxTime
        ++ "\tcapSeconds " ++ show proveAllCapSeconds ++ "\n"
    resultsExist <- doesFileExist resultsFile
    unless resultsExist $ writeFile resultsFile $ List.intercalate "\t"
      ["base", "jsemId", "pos", "posTime", "neg", "negTime", "typeCheck", "unknownConstants"] ++ "\n"
    -- Read strictly: a lazy read would keep the file open while it is appended to.
    done <- Set.fromList . map (BC.unpack . BC.takeWhile (/= '\t')) . drop 1 . BC.lines
              <$> B.readFile resultsFile
    problems <- filter (not . null . jspInferenceQuery) <$> loadJSeMProblemsFromFile jsemDataPath
    putStrLn $ "Problems with inference query: " ++ show (length problems)
      ++ " (already done: " ++ show (Set.size done) ++ ")"
    forM_ (zip [1 :: Int ..] problems) $ \(idx, problem) ->
      forM_ (jspInferenceQuery problem) $ \query -> do
        let baseName = printf "%03d_%s" idx (sanitize (jspJsemId problem)) :: String
        unless (baseName `Set.member` done) $ do
          putStr $ "[" ++ baseName ++ "] "
          result <- try $ proveAllOne setting outDir baseName problem query
          case result of
            Right () -> return ()
            Left (e :: SomeException) -> do
              putStrLn $ "ERROR: " ++ show e
              appendFile resultsFile $ baseName ++ "\t" ++ jspJsemId problem ++ "\terror\n"
    writeProveAllTrainingData outDir
  _ -> error $ unlines
    [ "Usage: jsem-train-eval-exe --prove-all jsemDataPath maxDepth maxTime outDir"
    , ""
    , "Runs plain Wani on every problem (the negation too when the proposition is not proved),"
    , "type-checks each proof found, and resumes from outDir/results.tsv when restarted."
    , "Each search is stopped after " ++ show proveAllCapSeconds ++ " s and recorded as TIMEOUT."
    ]

-- ============================================
-- --wani-term-roundtrip: does Wani rebuild its own proof from the term?
-- ============================================

preorderRules :: I.Tree QT.DTTrule DTT.Judgment -> [QT.DTTrule]
preorderRules t = I.ruleName t : concatMap preorderRules (I.daughters t)

-- | Feeds the term of a proof Wani found back to it, and reports whether the
-- same tree comes out.
rebuildFromTerm :: QT.ProofSearchSetting -> DTT.ProofSearchQuery -> I.Tree QT.DTTrule DTT.Judgment
                -> IO (String, [I.Tree QT.DTTrule DTT.Judgment], Double)
rebuildFromTerm setting query original = do
  let term = DTT.trm (I.node original)
  performMajorGC
  start <- getCurrentTime
  r <- try $ timeout (60 * 1000000) $ do
         ts <- Prove.proveWithTerm setting query term
         evaluate (length ts) >> return ts
  end <- getCurrentTime
  let (outcome, rebuilt) = case r of
        Left (e :: SomeException) -> ("error: " ++ show e, [])
        Right Nothing -> ("timeout", [])
        Right (Just ts)
          | original `elem` ts -> ("same", ts)
          | null ts -> ("no tree", ts)
          | otherwise -> ("different", ts)
  return (outcome, rebuilt, realToFrac (diffUTCTime end start))

-- | One small problem per proof construct; JSeM's proofs use few of them.
roundtripCases :: [(String, Maybe QT.LogicSystem, DTT.ProofSearchQuery)]
roundtripCases =
  [ ("impl-id",      intu, query [] (DTT.Pi p p))
  , ("modus-ponens", intu, query [DTT.Pi p q, p] q)
  , ("neg-intro",    intu, query [p] (neg (neg p)))
  , ("contra",       intu, query [neg p, p] DTT.Bot)
  , ("neg-hyp",      intu, query [neg p] (neg p))
  , ("efq",          intu, query [DTT.Bot] q)
  , ("efq-contra",   intu, query [neg p, p] q)
  , ("dne",          Just QT.Classical, query [] (DTT.Pi (neg (neg p)) p))
  , ("conj",         intu, query [p, q] (DTT.Sigma p q))
  , ("conj-swap",    intu, query [DTT.Sigma p q] (DTT.Sigma q p))
  , ("forall-inst",  intu, query [DTT.Pi DTT.Entity (bigP (DTT.Var 0))] (bigP a))
  , ("exists-intro", intu, query [bigP a] (DTT.Sigma DTT.Entity (bigP (DTT.Var 0))))
    -- The goal is not the function's result itself, so the proof has to take it
    -- apart: (π1((0 a)),(π2((0 a)),())).
  , ("proj-of-app",  intu, query [DTT.Pi DTT.Entity (DTT.Sigma DTT.Entity (bigQ (DTT.Var 0)))]
                                 (DTT.Sigma DTT.Entity (DTT.Sigma (bigQ (DTT.Var 0)) DTT.Top)))
  , ("disj-intro",   intu, query [p] (DTT.Disj p q))
  , ("disj-elim",    intu, query [DTT.Pi q r, DTT.Pi p r, DTT.Disj p q] r)
  , ("eq-refl",      intu, query [] (DTT.Eq DTT.Entity a a))
  , ("eq-subst",     intu, query [DTT.Eq DTT.Entity a b, bigP a] (bigP b))
  , ("top",          intu, query [] DTT.Top)
  ]
  where
    intu = Just QT.Intuitionistic
    sig = [ ("p", DTT.Type), ("q", DTT.Type), ("r", DTT.Type)
          , ("P", DTT.Pi DTT.Entity DTT.Type), ("Q", DTT.Pi DTT.Entity DTT.Type)
          , ("a", DTT.Entity), ("b", DTT.Entity) ]
    query = DTT.ProofSearchQuery sig
    p = DTT.Con "p"
    q = DTT.Con "q"
    r = DTT.Con "r"
    a = DTT.Con "a"
    b = DTT.Con "b"
    neg t = DTT.Pi t DTT.Bot
    bigP = DTT.App (DTT.Con "P")
    bigQ = DTT.App (DTT.Con "Q")

waniTermCasesMain :: IO ()
waniTermCasesMain = forM_ roundtripCases $ \(name, logic, query) -> do
  let setting = QT.defaultProofSearchSetting
        { QT.maxDepth = Just 9, QT.maxTime = Just 30000, QT.logicSystem = logic }
  putStr (printf "%-13s " name :: String)
  (trees, searchTime) <- runProveWithTree Nothing setting query
  case trees of
    [] -> putStrLn $ printf "not proved (search %.3fs)" (realToFrac searchTime :: Double)
    (original:_) -> do
      let term = DTT.trm (I.node original)
      (outcome, rebuilt, rebuildTime) <- rebuildFromTerm setting query original
      typeChecked <- typeCheckProof query term
      putStrLn $ printf "search %.3fs, rebuild %.3fs: %s, type check: %s"
        (realToFrac searchTime :: Double) rebuildTime outcome typeChecked
      putStrLn $ "  term:     " ++ TL.unpack (IText.toText term)
      putStrLn $ "  original: " ++ show (preorderRules original)
      unless (outcome == "same") $
        forM_ (take 1 rebuilt) $ \t -> putStrLn $ "  rebuilt:  " ++ show (preorderRules t)

waniTermRoundtripMain :: [String] -> IO ()
waniTermRoundtripMain args = case args of
  [jsemDataPath, depthStr, timeStr, idsStr] -> do
    let ids = Set.fromList (List.splitOn "," idsStr)
        setting = QT.defaultProofSearchSetting { QT.maxDepth = Just (read depthStr), QT.maxTime = Just (read timeStr) }
    problems <- filter (\p -> jspJsemId p `Set.member` ids && not (null (jspInferenceQuery p)))
                  <$> loadJSeMProblemsFromFile jsemDataPath
    putStrLn $ "Problems: " ++ show (length problems)
    outcomes <- forM problems $ \problem -> forM (jspInferenceQuery problem) $ \query -> do
      putStr $ "[" ++ jspJsemId problem ++ "] "
      (trees, searchTime) <- runProveWithTree Nothing setting query
      case trees of
        [] -> putStrLn "not proved" >> return "not proved"
        (original:_) -> do
          let term = DTT.trm (I.node original)
          (outcome, rebuilt, rebuildTime) <- rebuildFromTerm setting query original
          putStrLn $ printf "search %.3fs, with term %.3fs: %s" (realToFrac searchTime :: Double) rebuildTime outcome
          unless (outcome == "same") $ do
            putStrLn $ "  term:     " ++ TL.unpack (IText.toText term)
            putStrLn $ "  original: " ++ show (preorderRules original)
            forM_ (take 1 rebuilt) $ \t -> putStrLn $ "  rebuilt:  " ++ show (preorderRules t)
          return (takeWhile (/= ':') outcome)
    putStrLn ""
    forM_ (Map.toList (Map.fromListWith (+) [(o, 1 :: Int) | Just o <- outcomes])) $ \(o, n) ->
      putStrLn $ o ++ ": " ++ show n
  _ -> error "Usage: jsem-train-eval-exe --wani-term-roundtrip jsemDataPath maxDepth maxTime id1,id2,..."

-- ============================================
-- --wani-term-soundness: does Wani reject wrong terms?
-- ============================================

-- | Wrong terms, each next to a right term for the same goal so that a
-- rejection is not just a goal Wani cannot build at all. Contexts are newest
-- first. The axiom case is expected to pass: the pipeline's signature check,
-- not Wani, has to stop it.
soundnessCases :: [(String, Maybe QT.LogicSystem, DTT.ProofSearchQuery, Bool, DTT.Preterm)]
soundnessCases =
  [ ("var/right",          intu, query [p, neg s] (neg s), True, DTT.Var 1)
  , ("var/wrong-type",     intu, query [p, neg s] (neg s), False, DTT.Var 0)
  , ("const/right",        intu, query [p] (DTT.Pi p p), True, DTT.Lam (DTT.Var 0))
  , ("const/wrong",        intu, query [p] (DTT.Pi p p), False, DTT.Con "s")
  , ("lam/right-eta",      intu, query [p, DTT.Pi q p] (DTT.Pi p (DTT.Pi q p)), True, DTT.Lam (DTT.Var 2))
  , ("lam/right",          intu, query [p, DTT.Pi q p] (DTT.Pi p (DTT.Pi q p)), True, DTT.Lam (DTT.Lam (DTT.Var 1)))
  , ("lam/wrong-count",    intu, query [p, DTT.Pi q p] (DTT.Pi p (DTT.Pi q p)), False, DTT.Lam (DTT.Var 1))
  , ("pair/right",         intu, query [p, q, r] (DTT.Sigma p q), True, DTT.Pair (DTT.Var 0) (DTT.Var 1))
  , ("pair/wrong-extra",   intu, query [p, q, r] (DTT.Sigma p q), False, DTT.Pair (DTT.Var 0) (DTT.Pair (DTT.Var 1) (DTT.Var 2)))
  , ("pair3/right",        intu, query [p, q, r] (DTT.Sigma p (DTT.Sigma q r)), True, DTT.Pair (DTT.Var 0) (DTT.Pair (DTT.Var 1) (DTT.Var 2)))
  , ("pair3/wrong-short",  intu, query [p, q, r] (DTT.Sigma p (DTT.Sigma q r)), False, DTT.Pair (DTT.Var 0) (DTT.Var 1))
  , ("app/right",          intu, query [p, q, DTT.Pi p r] r, True, DTT.App (DTT.Var 2) (DTT.Var 0))
  , ("app/wrong-arg",      intu, query [p, q, DTT.Pi p r] r, False, DTT.App (DTT.Var 2) (DTT.Var 1))
  , ("app/wrong-function", intu, query [p, q, DTT.Pi p r] r, False, DTT.App (DTT.Var 0) (DTT.Var 1))
  , ("forall/right",       intu, query [DTT.Pi DTT.Entity (bigP (DTT.Var 0))] (bigP a), True, DTT.App (DTT.Var 0) a)
  , ("forall/wrong-inst",  intu, query [DTT.Pi DTT.Entity (bigP (DTT.Var 0))] (bigP a), False, DTT.App (DTT.Var 0) b)
  , ("exists/right",       intu, query [bigP a] (DTT.Sigma DTT.Entity (bigP (DTT.Var 0))), True, DTT.Pair a (DTT.Var 0))
  , ("exists/wrong-wit",   intu, query [bigP a] (DTT.Sigma DTT.Entity (bigP (DTT.Var 0))), False, DTT.Pair b (DTT.Var 0))
  , ("proj/right",         intu, query [DTT.Sigma p q] p, True, DTT.Proj DTT.Fst (DTT.Var 0))
  , ("proj/wrong",         intu, query [DTT.Sigma p q] p, False, DTT.Proj DTT.Snd (DTT.Var 0))
  , ("inj/right",          intu, query [p] (DTT.Disj p q), True, DTT.Iota DTT.Fst (DTT.Var 0))
  , ("inj/wrong",          intu, query [p] (DTT.Disj p q), False, DTT.Iota DTT.Snd (DTT.Var 0))
  , ("unpack/right",       intu, query [DTT.Pi q r, DTT.Pi p r, DTT.Disj p q] r, True, DTT.Unpack (DTT.Var 2) (DTT.Lam r) (DTT.Var 1) (DTT.Var 0))
  , ("unpack/wrong-cases", intu, query [DTT.Pi q r, DTT.Pi p r, DTT.Disj p q] r, False, DTT.Unpack (DTT.Var 2) (DTT.Lam r) (DTT.Var 0) (DTT.Var 1))
  , ("efq/right",          intu, query [DTT.Bot, q] p, True, internal " efq " (DTT.Var 0))
  , ("efq/wrong",          intu, query [DTT.Bot, q] p, False, internal " efq " (DTT.Var 1))
  , ("dne/right",          clas, query [neg (neg p), q] p, True, internal " dne " (DTT.Var 0))
  , ("dne/wrong",          clas, query [neg (neg p), q] p, False, internal " dne " (DTT.Var 1))
  , ("unbound/right",      intu, query [p] p, True, DTT.Var 0)
  , ("unbound/wrong",      intu, query [p] p, False, DTT.Var 5)
  , ("lam/wrong-body",     intu, query [p, DTT.Pi q p] (DTT.Pi p (DTT.Pi q p)), False, DTT.Lam (DTT.Lam (DTT.Var 0)))
  , ("forall-i/right",     intu, query [] (DTT.Pi DTT.Entity (DTT.Pi (bigP (DTT.Var 0)) (bigP (DTT.Var 1)))), True, DTT.Lam (DTT.Lam (DTT.Var 0)))
  , ("forall-i/wrong",     intu, query [] (DTT.Pi DTT.Entity (DTT.Pi (bigP (DTT.Var 0)) (bigP (DTT.Var 1)))), False, DTT.Lam (DTT.Lam (DTT.Var 1)))
  , ("pair/right-eta",     intu, query [p, DTT.Sigma q r] (DTT.Sigma p (DTT.Sigma q r)), True, DTT.Pair (DTT.Var 0) (DTT.Var 1))
  , ("compound/right",     intu, query [qOfApp] goalOfApp, True, DTT.Pair (DTT.Proj DTT.Fst fa) (DTT.Pair (DTT.Proj DTT.Snd fa) DTT.Unit))
  , ("compound/wrong",     intu, query [qOfApp] goalOfApp, False, DTT.Pair (DTT.Proj DTT.Fst fa) (DTT.Pair (DTT.Proj DTT.Fst fa) DTT.Unit))
  , ("unpack/right-ctx2",  intu, query [DTT.Pi q r, DTT.Pi p r, DTT.Disj p q, DTT.Disj q p] r, True, DTT.Unpack (DTT.Var 2) (DTT.Lam r) (DTT.Var 1) (DTT.Var 0))
  , ("unpack/wrong-disj",  intu, query [DTT.Pi q r, DTT.Pi p r, DTT.Disj p q, DTT.Disj q p] r, False, DTT.Unpack (DTT.Var 3) (DTT.Lam r) (DTT.Var 1) (DTT.Var 0))
  , ("unpack/wrong-motive", intu, query [DTT.Pi q r, DTT.Pi p r, DTT.Disj p q] r, False, DTT.Unpack (DTT.Var 2) (DTT.Lam q) (DTT.Var 1) (DTT.Var 0))
  , ("top/right",          intu, query [p] DTT.Top, True, DTT.Unit)
  , ("top/wrong",          intu, query [p] DTT.Top, False, DTT.Var 0)
  , ("dne/wrong-form",     clas, query [neg (neg p), q] p, False, DTT.Var 0)
  , ("eq-refl/right",      intu, query [] (DTT.Eq DTT.Entity a a), True, eqIntro a)
  , ("eq-refl/wrong",      intu, query [] (DTT.Eq DTT.Entity a a), False, eqIntro b)
  , ("eq-subst/right",     intu, query [DTT.Eq DTT.Entity a b, bigP a] (bigP b), True, eqSubst b)
  , ("eq-subst/wrong",     intu, query [DTT.Eq DTT.Entity a b, bigP a] (bigP b), False, eqSubst a)
  , ("form/right",         intu, query [] DTT.Type, True, bigP a)
  , ("form/wrong-arg",     intu, query [] DTT.Type, False, bigP p)
  , ("form/wrong-function", intu, query [] DTT.Type, False, DTT.App p a)
  , ("axiom/passes",       intu, DTT.ProofSearchQuery (("cheat", p) : sig) [] p, True, DTT.Con "cheat")
  ]
  where
    intu = Just QT.Intuitionistic
    clas = Just QT.Classical
    sig = [ ("p", DTT.Type), ("q", DTT.Type), ("r", DTT.Type), ("s", DTT.Type)
          , ("P", DTT.Pi DTT.Entity DTT.Type), ("Q", DTT.Pi DTT.Entity DTT.Type)
          , ("a", DTT.Entity), ("b", DTT.Entity) ]
    query = DTT.ProofSearchQuery sig
    p = DTT.Con "p"
    q = DTT.Con "q"
    r = DTT.Con "r"
    s = DTT.Con "s"
    a = DTT.Con "a"
    b = DTT.Con "b"
    neg t = DTT.Pi t DTT.Bot
    bigP = DTT.App (DTT.Con "P")
    internal name = DTT.App (DTT.Con name)
    -- proj-of-app of --wani-term-cases: the term needs a compound function.
    qOfApp = DTT.Pi DTT.Entity (DTT.Sigma DTT.Entity (DTT.App (DTT.Con "Q") (DTT.Var 0)))
    goalOfApp = DTT.Sigma DTT.Entity (DTT.Sigma (DTT.App (DTT.Con "Q") (DTT.Var 0)) DTT.Top)
    fa = DTT.App (DTT.Var 0) a
    -- The terms Wani's own proofs use for eq-refl and eq-subst of --wani-term-cases;
    -- eqSubst a claims P a rather than P b.
    eqIntro = DTT.App (DTT.App (DTT.Con "forwardEqIntro") DTT.Entity)
    eqSubst x = foldl DTT.App (DTT.Con "eqElim") [DTT.Var 1, x,
                  foldl DTT.App (DTT.Con "eqElim") [DTT.Con "forwardEqIntro", DTT.Entity, b, b, eqIntro b, a, DTT.Var 0]]

waniTermSoundnessMain :: IO ()
waniTermSoundnessMain = do
  results <- forM soundnessCases $ \(name, logic, query, expectTree, term) -> do
    let setting = QT.defaultProofSearchSetting
          { QT.maxDepth = Just 9, QT.maxTime = Just 30000, QT.logicSystem = logic }
    built <- try $ timeout (60 * 1000000) $ do
               ts <- Prove.proveWithTerm setting query term
               evaluate (length ts)
    typeChecked <- typeCheckProof query term
    let (outcome, ok) = case built of
          Left (e :: SomeException) -> ("error: " ++ takeWhile (/= '\n') (show e), False)
          Right Nothing -> ("timeout", False)
          Right (Just n) -> (show n ++ " tree(s)", (n > 0) == expectTree)
    putStrLn $ printf "%-4s %-19s expect %-7s got %-10s type check: %s"
      (if ok then "ok" else "FAIL" :: String) name (if expectTree then "tree" else "no tree" :: String) outcome typeChecked
    return ok
  putStrLn $ printf "\n%d / %d as expected" (length (filter id results)) (length results)

-- ============================================
-- --llm-build: training data from problems and proof terms a language model wrote
-- ============================================

llmBuildMain :: [String] -> IO ()
llmBuildMain args = case args of
  [problemsFile, outDir] -> do
    createDirectoryIfMissing True outDir
    problems <- LlmTerm.readProblems problemsFile
    outcomes <- forM (zip [1 :: Int ..] problems) $ \(idx, p) -> case p of
      Left err -> do
        putStrLn $ printf "[%d] not read: %s" idx err
        return (printf "%d\t-\t-\tnot read\t%s" idx (oneLine err), Nothing)
      Right problem -> llmBuildOne idx problem
    writeFile (outDir </> "results.tsv") $ unlines $
      List.intercalate "\t" ["idx", "name", "logic", "stage", "detail", "search", "searchTime", "trees", "buildTime", "typeCheck", "pairs"]
      : map fst outcomes
    let training = catMaybes (map snd outcomes)
        stageCount s = length [() | (row, _) <- outcomes, (List.splitOn "\t" row !! 3) == s]
        labels = Map.fromListWith (+) [ (show l, 1 :: Int)
                                      | t <- training, (_, r) <- jspJudgmentRules t, Just l <- [BR.dttruleToRuleLabel r] ]
    B.writeFile (outDir </> "training.bin") (encode training)
    putStrLn ""
    putStrLn $ "Problems:        " ++ show (length outcomes)
    forM_ ["not read", "not converted", "no tree", "tree"] $ \s ->
      putStrLn $ printf "  %-14s %d" (s ++ ":") (stageCount s)
    putStrLn $ "Training data:   " ++ (outDir </> "training.bin")
      ++ " (" ++ show (sum (map (length . jspJudgmentRules) training)) ++ " pairs)"
    putStrLn $ "Rule labels:     " ++ show (Map.toList labels)
  _ -> error "Usage: jsem-train-eval-exe --llm-build problems.jsonl outDir"
  where
    oneLine = map (\c -> if c `elem` ("\t\n\r" :: String) then ' ' else c)

-- | One problem: convert it, record whether plain Wani proves it on its own, and build
-- Wani's tree from the term. Only a tree becomes training data.
llmBuildOne :: Int -> LlmTerm.LlmProblem -> IO (String, Maybe JSeMProblemData)
llmBuildOne idx problem = do
  let name = LlmTerm.lpName problem
      row stage detail rest = List.intercalate "\t" ([show idx, name, LlmTerm.lpLogic problem, stage, oneLine detail] ++ rest)
  putStr $ printf "[%d] %s: " idx name
  case LlmTerm.elaborateProblem problem of
    Left err -> do
      putStrLn $ "not converted: " ++ err
      return (row "not converted" err ["-", "-", "-", "-", "-", "-"], Nothing)
    Right el -> do
      let query = LlmTerm.elQuery el
          term = LlmTerm.elTerm el
          logic = Just (LlmTerm.elLogic el)
          searchSetting = QT.defaultProofSearchSetting { QT.maxDepth = Just 9, QT.maxTime = Just 30000, QT.logicSystem = logic }
          buildSetting = searchSetting { QT.maxDepth = Just 15 }
      searched <- try $ timeout (120 * 1000000) (runProveWithTree Nothing searchSetting query)
      let (search, searchTime) = case searched of
            Left (_ :: SomeException) -> ("error", "-")
            Right Nothing -> ("timeout", "-")
            Right (Just ([], t)) -> ("not proved", printf "%.3f" (realToFrac t :: Double))
            Right (Just (_, t)) -> ("proved", printf "%.3f" (realToFrac t :: Double))
      start <- getCurrentTime
      built <- try $ timeout (60 * 1000000) $ do
        ts <- Prove.proveWithTerm buildSetting query term
        evaluate (length ts) >> return ts
      end <- getCurrentTime
      typeChecked <- typeCheckProof query term
      let buildTime = printf "%.3f" (realToFrac (diffUTCTime end start) :: Double) :: String
          termText = TL.unpack (IText.toText term)
      case built of
        Right (Just ts@(tree : _)) -> do
          let pairs = proofNodePairs (toProofNode tree)
          putStrLn $ printf "tree (%d), %d pairs; plain Wani %s" (length ts) (length pairs) search
          return ( row "tree" termText [search, searchTime, show (length ts), buildTime, typeChecked, show (length pairs)]
                 , Just (JSeMProblemData name pairs (Just query)) )
        other -> do
          let detail = case other of
                Left (e :: SomeException) -> "error: " ++ takeWhile (/= '\n') (show e)
                Right Nothing -> "timeout"
                _ -> "no tree"
          putStrLn $ printf "%s; plain Wani %s" detail search
          return (row "no tree" (detail ++ ": " ++ termText) [search, searchTime, "0", buildTime, typeChecked, "0"], Nothing)
  where
    oneLine = map (\c -> if c `elem` ("\t\n\r" :: String) then ' ' else c)

-- ============================================
-- --wani-term-llm-cases: can Wani build its tree from a term an LLM wrote?
-- ============================================

-- | TPTP problems Wani failed on in the evaluation runs, with goals and proof
-- terms written by hand (by Claude), since src/TPTP/Convert.hs mistranslates some.
-- ↔ is a pair of implications, as in Convert.hs.
llmCases :: [(String, DTT.ProofSearchQuery, DTT.Preterm)]
llmCases =
  [ ( "SYN919+1"
    , query [("r", pred2)] $
        imp (conj (forall2 (imp (r x1 x0) (r x0 x1)))
                  (forall3 (imp (conj (r x2 x1) (r x1 x0)) (r x2 x0))))
            (forall2 (imp (r x1 x0) (r x1 x1)))
    , DTT.Lam $ DTT.Lam $ DTT.Lam $ DTT.Lam $
        DTT.App (apps (DTT.Proj DTT.Snd (DTT.Var 3)) [DTT.Var 2, DTT.Var 1, DTT.Var 2])
                (DTT.Pair (DTT.Var 0) (apps (DTT.Proj DTT.Fst (DTT.Var 3)) [DTT.Var 2, DTT.Var 1, DTT.Var 0]))
    )
  , ( "SYN922+1"
    , query [("p", pred1), ("q", pred1)] $
        iff (DTT.Pi DTT.Entity (conj (p x0) (q x0)))
            (conj (DTT.Pi DTT.Entity (p x0)) (DTT.Pi DTT.Entity (q x0)))
    , DTT.Pair
        (DTT.Lam $ DTT.Pair (DTT.Lam $ DTT.Proj DTT.Fst (DTT.App (DTT.Var 1) (DTT.Var 0)))
                            (DTT.Lam $ DTT.Proj DTT.Snd (DTT.App (DTT.Var 1) (DTT.Var 0))))
        (DTT.Lam $ DTT.Lam $ DTT.Pair (DTT.App (DTT.Proj DTT.Fst (DTT.Var 1)) (DTT.Var 0))
                                      (DTT.App (DTT.Proj DTT.Snd (DTT.Var 1)) (DTT.Var 0)))
    )
  , ( "SYN936+1"
    , query [("c", DTT.Type), ("p", pred1)] $
        iff (DTT.Pi DTT.Entity (imp c (p x0)))
            (imp c (DTT.Pi DTT.Entity (p x0)))
    , DTT.Pair
        (DTT.Lam $ DTT.Lam $ DTT.Lam $ apps (DTT.Var 2) [DTT.Var 0, DTT.Var 1])
        (DTT.Lam $ DTT.Lam $ DTT.Lam $ apps (DTT.Var 2) [DTT.Var 0, DTT.Var 1])
    )
  , ( "SYN724+1"
    , query [("r", pred1), ("s", pred1)] $
        iff (DTT.Pi DTT.Entity (imp (r1 x0) (s1 x0)))
            (DTT.Pi DTT.Entity (iff (conj (r1 x0) (s1 x0)) (r1 x0)))
    , DTT.Pair
        (DTT.Lam $ DTT.Lam $ DTT.Pair
           (DTT.Lam $ DTT.Proj DTT.Fst (DTT.Var 0))
           (DTT.Lam $ DTT.Pair (DTT.Var 0) (apps (DTT.Var 2) [DTT.Var 1, DTT.Var 0])))
        (DTT.Lam $ DTT.Lam $ DTT.Lam $
           DTT.Proj DTT.Snd (DTT.App (DTT.Proj DTT.Snd (DTT.App (DTT.Var 2) (DTT.Var 1))) (DTT.Var 0)))
    )
  , ( "SYN966+1"
    , query [("eq", pred2), ("a_member_of", pred2)] $
        imp (forall2 (iff (eq x1 x0) (DTT.Pi DTT.Entity (iff (member x0 x2) (member x0 x1)))))
            (forall2 (imp (eq x1 x0) (eq x0 x1)))
    , let k = DTT.App (DTT.Proj DTT.Fst (apps (DTT.Var 4) [DTT.Var 3, DTT.Var 2])) (DTT.Var 1)
          kz = DTT.App k (DTT.Var 0)
      in DTT.Lam $ DTT.Lam $ DTT.Lam $ DTT.Lam $
           DTT.App (DTT.Proj DTT.Snd (apps (DTT.Var 3) [DTT.Var 1, DTT.Var 2]))
                   (DTT.Lam $ DTT.Pair (DTT.Proj DTT.Snd kz) (DTT.Proj DTT.Fst kz))
    )
  ]
  where
    query sig = DTT.ProofSearchQuery sig []
    pred1 = DTT.Pi DTT.Entity DTT.Type
    pred2 = DTT.Pi DTT.Entity (DTT.Pi DTT.Entity DTT.Type)
    shift1 t = DTT.shiftIndices t 1 0
    imp a b = DTT.Pi a (shift1 b)
    conj a b = DTT.Sigma a (shift1 b)
    iff a b = conj (imp a b) (imp b a)
    forall2 = DTT.Pi DTT.Entity . DTT.Pi DTT.Entity
    forall3 = DTT.Pi DTT.Entity . forall2
    apps = foldl DTT.App
    x0 = DTT.Var 0
    x1 = DTT.Var 1
    x2 = DTT.Var 2
    c = DTT.Con "c"
    p = DTT.App (DTT.Con "p")
    q = DTT.App (DTT.Con "q")
    r1 = DTT.App (DTT.Con "r")
    s1 = DTT.App (DTT.Con "s")
    r a b = apps (DTT.Con "r") [a, b]
    eq a b = apps (DTT.Con "eq") [a, b]
    member a b = apps (DTT.Con "a_member_of") [a, b]

waniTermLlmCasesMain :: IO ()
waniTermLlmCasesMain = forM_ llmCases (runLlmCase QT.Intuitionistic 9)

runLlmCase :: QT.LogicSystem -> Int -> (String, DTT.ProofSearchQuery, DTT.Preterm) -> IO ()
runLlmCase logic buildDepth (name, query@(DTT.ProofSearchQuery _ _ goal), term) = do
  let setting = QT.defaultProofSearchSetting
        { QT.maxDepth = Just 9, QT.maxTime = Just 30000, QT.logicSystem = Just logic }
      buildSetting = setting { QT.maxDepth = Just buildDepth }
  putStrLn name
  putStrLn $ "  goal: " ++ TL.unpack (IText.toText goal)
  putStrLn $ "  term: " ++ TL.unpack (IText.toText term)
  searched <- timeout (120 * 1000000) (runProveWithTree Nothing setting query)
  putStrLn $ "  search: " ++ case searched of
    Nothing -> "timeout (120s)"
    Just ([], t) -> printf "not proved (%.3fs)" (realToFrac t :: Double)
    Just (_, t) -> printf "proved (%.3fs)" (realToFrac t :: Double)
  performMajorGC
  start <- getCurrentTime
  built <- try $ timeout (60 * 1000000) $ do
             ts <- Prove.proveWithTerm buildSetting query term
             evaluate (length ts) >> return ts
  end <- getCurrentTime
  let buildTime = realToFrac (diffUTCTime end start) :: Double
  putStrLn $ "  with term: " ++ case built of
    Left (e :: SomeException) -> "error: " ++ show e
    Right Nothing -> "timeout (60s)"
    Right (Just []) -> printf "no tree (%.3fs)" buildTime
    Right (Just ts) -> printf "%d tree(s) (%.3fs)" (length ts) buildTime
  case built of
    Right (Just (t:_)) -> do
      putStrLn $ "  rules: " ++ show (preorderRules t)
      needed <- minBuildDepth buildSetting query term
      putStrLn $ printf "  depth: needed %s, tree height %d, term depth %d" (maybe "?" show needed) (treeHeight t) (termDepth term)
    _ -> return ()
  typeChecked <- typeCheckProof query term
  putStrLn $ "  type check: " ++ typeChecked

-- | The smallest depth limit at which Wani builds the tree; proveWithTerm
-- deepens on its own but does not say where it succeeded.
minBuildDepth :: QT.ProofSearchSetting -> DTT.ProofSearchQuery -> DTT.Preterm -> IO (Maybe Int)
minBuildDepth setting query term = fmap join $ timeout (60 * 1000000) $ go 1
  where
    limit = fromMaybe 9 (QT.maxDepth setting)
    go d
      | d > limit = return Nothing
      | otherwise = do
          ts <- Prove.proveWithTerm setting { QT.maxDepth = Just d } query term
          if null ts then go (d + 1) else return (Just d)

treeHeight :: I.Tree QT.DTTrule DTT.Judgment -> Int
treeHeight t = 1 + maximum (0 : map treeHeight (I.daughters t))

termDepth :: DTT.Preterm -> Int
termDepth t = 1 + maximum (0 : map termDepth (subterms t))
  where
    subterms u = case u of
      DTT.Pi a b         -> [a, b]
      DTT.Lam m          -> [m]
      DTT.App m n        -> [m, n]
      DTT.Not m          -> [m]
      DTT.Sigma a b      -> [a, b]
      DTT.Pair m n       -> [m, n]
      DTT.Proj _ m       -> [m]
      DTT.Disj a b       -> [a, b]
      DTT.Iota _ m       -> [m]
      DTT.Unpack p l m n -> [p, l, m, n]
      DTT.Eq a m n       -> [a, m, n]
      DTT.Refl a m       -> [a, m]
      DTT.Idpeel p e r   -> [p, e, r]
      _                  -> []

-- ============================================
-- --wani-term-llm-sample: the same check on 30 TPTP problems sampled at random
-- ============================================

-- | Problems sampled (seed 20261023) from the TPTP theorems plain Wani did not
-- solve and Convert.hs translates correctly, written by Claude with named
-- variables. ∨ is ¬(¬A ∧ ¬B), as in Convert.hs. "dom" is an entity, since TPTP
-- assumes a non-empty domain and DTT does not. Classical mode has no efq, so
-- classical proofs get ⊥-elimination from dne.
llmSampleCases :: [(String, QT.LogicSystem, [(DTT.ConName, N.Preterm)], [(String, N.Preterm)], N.Preterm, Maybe N.Preterm)]
llmSampleCases =
  [ ( "SYN047+1", classical, props ["p", "q", "r", "s"], []
    , iff (imp (conj (c "p") (imp (c "q") (c "r"))) (c "s"))
          (conj (disj (neg (c "p")) (disj (c "q") (c "s"))) (disj (neg (c "p")) (disj (neg (c "r")) (c "s"))))
    , Just $
        let nnp = lam "np" (N.App (v "np") (p1 (v "x")))
            noq = lam "hq" (N.App (p2 (v "e")) (N.Pair nnp (lam "k2" (N.App (v "k2") (N.Pair (lam "nr" (N.App (v "nr") (N.App (p2 (v "x")) (v "hq")))) (v "ns"))))))
        in N.Pair
             (lam "f" (N.Pair
                (lam "u" (N.App (p1 (v "u")) (lam "hp" (N.App (p2 (v "u")) (lam "w" (N.App (p2 (v "w")) (N.App (v "f") (N.Pair (v "hp") (lam "hq" (absurd (N.App (p1 (v "w")) (v "hq"))))))))))))
                (lam "u" (N.App (p1 (v "u")) (lam "hp" (N.App (p2 (v "u")) (lam "w" (N.App (p1 (v "w")) (lam "hr" (N.App (p2 (v "w")) (N.App (v "f") (N.Pair (v "hp") (lam "hq" (v "hr"))))))))))))))
             (lam "e" (lam "x" (dne (lam "ns" (N.App (p1 (v "e")) (N.Pair nnp (lam "k" (N.App (v "k") (N.Pair noq (v "ns"))))))))))
    )
  , ( "SYN050+1", intuitionistic, dom : preds 1 ["big_p", "big_q", "big_r", "big_s"], []
    , imp (allE ["x", "y"] (exE ["z"] (allE ["w"] (imp (conj (a1 "big_p" "x") (a1 "big_q" "y")) (conj (a1 "big_r" "z") (a1 "big_s" "w"))))))
          (exE ["x1", "y1"] (imp (conj (a1 "big_p" "x1") (a1 "big_q" "y1")) (exE ["z1"] (a1 "big_r" "z1"))))
    , Just $
        let hdd = apps (v "h") [c "dom", c "dom"]
        in lam "h" (N.Pair (c "dom") (N.Pair (c "dom") (lam "pq" (N.Pair (p1 hdd) (p1 (apps (p2 hdd) [c "dom", v "pq"]))))))
    )
  , ( "SYN051+1", classical, props ["p"] ++ preds 1 ["big_f"]
    , [ ("a2", exE ["x"] (imp (a1 "big_f" "x") (c "p")))
      , ("a1", exE ["x"] (imp (c "p") (a1 "big_f" "x"))) ]
    , exE ["x"] (iff (c "p") (a1 "big_f" "x"))
    , Just $
        let np = lam "hp" (N.App (v "k") (N.Pair (p1 (v "a1")) (N.Pair (lam "h" (N.App (p2 (v "a1")) (v "hp"))) (lam "h" (v "hp")))))
        in dne (lam "k" (N.App (v "k") (N.Pair (p1 (v "a2")) (N.Pair (lam "hp" (absurd (N.App np (v "hp")))) (p2 (v "a2"))))))
    )
  , ( "SYN057+1", intuitionistic, preds 1 ["big_f", "big_g", "big_h", "big_i", "big_j"]
    , [ ("a4", imp (exE ["x"] (conj (a1 "big_h" "x") (neg (a1 "big_g" "x")))) (allE ["x1"] (imp (a1 "big_i" "x1") (neg (a1 "big_h" "x1")))))
      , ("a3", allE ["x"] (imp (conj (a1 "big_j" "x") (a1 "big_i" "x")) (a1 "big_f" "x")))
      , ("a2", allE ["x"] (imp (a1 "big_f" "x") (a1 "big_h" "x")))
      , ("a1", exE ["x"] (conj (a1 "big_f" "x") (neg (a1 "big_g" "x")))) ]
    , allE ["x"] (imp (a1 "big_j" "x") (neg (a1 "big_i" "x")))
    , Just $
        let x0 = p1 (v "a1")
            h0 = apps (v "a2") [x0, p1 (p2 (v "a1"))]
            hx = apps (v "a2") [v "x", apps (v "a3") [v "x", N.Pair (v "j") (v "i")]]
        in lams ["x", "j", "i"] (apps (v "a4") [N.Pair x0 (N.Pair h0 (p2 (p2 (v "a1")))), v "x", v "i", hx])
    )
  , ( "SYN068+1", intuitionistic, preds 1 ["big_f", "big_g", "big_j"] ++ preds 2 ["big_h"]
    , [ ("a2", exE ["x"] (conj (a1 "big_j" "x") (allE ["y"] (imp (a1 "big_g" "y") (a2 "big_h" "x" "y")))))
      , ("a1", allE ["x"] (imp (a1 "big_f" "x") (conj (exE ["y"] (conj (a1 "big_g" "y") (a2 "big_h" "x" "y")))
                                                     (exE ["y1"] (conj (a1 "big_g" "y1") (neg (a2 "big_h" "x" "y1"))))))) ]
    , exE ["x"] (conj (a1 "big_j" "x") (neg (a1 "big_f" "x")))
    , Just $
        let x0 = p1 (v "a2")
            e = p2 (apps (v "a1") [x0, v "f"])
        in N.Pair x0 (N.Pair (p1 (p2 (v "a2"))) (lam "f" (N.App (p2 (p2 e)) (apps (p2 (p2 (v "a2"))) [p1 e, p1 (p2 e)]))))
    )
  , ( "SYN323+1", intuitionistic, dom : preds 2 ["big_f", "big_g"], []
    , exE ["y"] (imp (allE ["x"] (imp (imp (a2 "big_f" "x" "y") (a2 "big_f" "y" "x")) (a2 "big_g" "x" "y")))
                     (neg (allE ["x"] (imp (imp (a2 "big_f" "x" "y") (a2 "big_f" "y" "x")) (neg (a2 "big_g" "x" "y"))))))
    , Just $ N.Pair (c "dom") (lam "h1" (lam "h2" (apps (v "h2") [c "dom", idf, apps (v "h1") [c "dom", idf]])))
    )
  , ( "SYN325+1", classical, dom : preds 2 ["big_f"] ++ preds 1 ["big_g"], []
    , exE ["x"] (allE ["y"] (phi325 "x" "y"))
    , Just $
        let l1 = lams ["x", "ngx", "nfx"] (N.App (v "k") (N.Pair (v "x") (lams ["y", "h"]
                   (absurd (N.App (v "ngx") (p2 (N.App (v "h") (lam "f" (absurd (N.App (v "nfx") (v "f")))))))))))
            nngx = lams ["x2", "ngx2"] (N.App (v "k") (N.Pair (v "x2") (lams ["y2", "h2"]
                     (dne (lam "ng" (N.App (v "ngx2") (p2 (N.App (v "h2") (lam "w" (dne (apps l1 [v "y2", v "ng"])))))))))))
        in dne (lam "k" (N.App (v "k") (N.Pair (c "dom") (lams ["y", "h"] (dne (N.App nngx (v "y")))))))
    )
  , ( "SYN331+1", classical, dom : preds 2 ["big_f"], []
    , exE ["x", "y"] (allE ["z"] (phi331 (v "x") (v "y") (v "z")))
    , Just $
        let l1 = lams ["w", "nfw"] (N.App (v "k") (N.Pair (v "w") (N.Pair (v "w") (lams ["z", "a", "b", "cc", "e"]
                   (lam "u0" (N.App (v "e") (N.Pair (v "nfw") (lam "fzz" (N.App (v "nfw") (N.App (p2 (v "cc")) (v "fzz")))))))))))
            phidd = lams ["z", "a", "b", "cc", "e"] (lam "u" (N.App (v "k") (N.Pair (v "z") (N.Pair (c "dom") (lams ["z1", "a1", "b1", "c1", "e1"]
                      (lam "u1" (apps l1 [v "z1", lam "f" (N.App (p1 (v "u")) (N.App (p2 (v "c1")) (v "f")))])))))))
        in dne (lam "k" (N.App (v "k") (N.Pair (c "dom") (N.Pair (c "dom") phidd))))
    )
  , ( "SYN334+1", classical, preds 2 ["big_f", "big_g"], [], N.Top, Nothing )
  , ( "SYN336+1", classical, preds 2 ["big_f"], []
    , allE ["x"] (exE ["y1", "y2"] (allE ["z"] (phi336 (v "x") (v "y1") (v "y2") (v "z"))))
    , Just $
        let l = lams ["y", "n"] (N.App (v "k") (N.Pair (v "y") (N.Pair (v "x") (lams ["z2", "a2", "b2", "c2", "e2"] (absurd (N.App (v "n") (v "e2")))))))
        in lam "x" (dne (lam "k" (N.App (v "k") (N.Pair (v "x") (N.Pair (v "x") (lams ["z", "a", "b", "cc", "e"] (dne (N.App l (v "z")))))))))
    )
  , ( "SYN341+1", classical, dom : preds 3 ["big_f"], []
    , exE ["x1"] (allE ["x2"] (exE ["x3"] (allE ["x4"] (imp (a3 "big_f" "x1" "x2" "x3") (a3 "big_f" "x2" "x3" "x4")))))
    , Just $
        dne (lam "k" (N.App (v "k") (N.Pair (c "dom") (lam "a" (dne (lam "n1" (N.App (v "k") (N.Pair (v "a") (lam "b" (dne (lam "n2"
          (N.App (v "n1") (N.Pair (v "b") (lams ["x4", "f"] (dne (lam "nab"
            (N.App (v "n2") (N.Pair (v "x4") (lams ["y", "fab"] (absurd (N.App (v "nab") (v "fab"))))))))))))))))))))))
    )
  , ( "SYN345+1", classical, preds 3 ["big_f"], [], N.Top, Nothing )
  , ( "SYN351+1", classical, preds 4 ["big_f"], [], N.Top, Nothing )
  , ( "SYN352+1", classical, preds 2 ["big_f"], []
    , allE ["x1", "x2"] (exE ["y1", "y2"] (allE ["z"] (phi352 (v "x1") (v "x2") (v "y1") (v "y2") (v "z"))))
    , Just $
        let refl' = N.Pair idf idf
            l = lams ["w", "fww"] (N.App (v "k") (N.Pair (v "w") (N.Pair (v "w") (lams ["z2", "a2", "b2", "c2"] (N.Pair (v "fww") refl')))))
        in lams ["x1", "x2"] (dne (lam "k" (N.App (v "k") (N.Pair (v "x2") (N.Pair (v "x2") (lams ["z", "a", "b", "cc"]
             (absurd (apps l [v "z", N.App (v "cc") (lam "f" refl')]))))))))
    )
  , ( "SYN353+1", classical, preds 3 ["big_f"], [], N.Top, Nothing )
  , ( "SYN359+1", intuitionistic, preds 1 ["big_r"] ++ preds 2 ["big_q"], []
    , imp (conj (exE ["x"] (a1 "big_r" "x")) (conj (allE ["y"] (imp (a1 "big_r" "y") (exE ["z"] (a2 "big_q" "y" "z"))))
                                                  (allE ["x", "y"] (imp (a2 "big_q" "x" "y") (a2 "big_q" "x" "x")))))
          (exE ["x", "y"] (conj (a2 "big_q" "x" "y") (a1 "big_r" "y")))
    , Just $
        let x0 = p1 (p1 (v "h"))
            e = apps (p1 (p2 (v "h"))) [x0, p2 (p1 (v "h"))]
            q = apps (p2 (p2 (v "h"))) [x0, p1 e, p2 e]
        in lam "h" (N.Pair x0 (N.Pair x0 (N.Pair q (p2 (p1 (v "h"))))))
    )
  , ( "SYN362+1", intuitionistic, preds 1 ["big_p"] ++ preds 2 ["big_r"], []
    , imp (conj (allE ["y"] (exE ["w"] (a2 "big_r" "y" "w"))) (exE ["z"] (allE ["x"] (imp (a1 "big_p" "x") (neg (a2 "big_r" "z" "x"))))))
          (exE ["x"] (neg (a1 "big_p" "x")))
    , Just $
        let e2 = p2 (v "h")
            e1 = N.App (p1 (v "h")) (p1 e2)
        in lam "h" (N.Pair (p1 e1) (lam "p" (apps (p2 e2) [p1 e1, v "p", p2 e1])))
    )
  , ( "SYN366+1", intuitionistic, preds 2 ["big_r"], []
    , imp (conj (allE ["u", "v"] (iff (a2 "big_r" "u" "u") (a2 "big_r" "u" "v"))) (allE ["w", "z"] (iff (a2 "big_r" "w" "w") (a2 "big_r" "z" "w"))))
          (imp (exE ["x"] (a2 "big_r" "x" "x")) (allE ["y"] (a2 "big_r" "y" "y")))
    , Just $ lams ["h", "e", "y"] (N.App (p2 (apps (p1 (v "h")) [v "y", p1 (v "e")])) (N.App (p1 (apps (p2 (v "h")) [p1 (v "e"), v "y"])) (p2 (v "e"))))
    )
  , ( "SYN379+1", intuitionistic, dom : preds 1 ["big_p"] ++ preds 3 ["big_q"], []
    , imp (allE ["x"] (a1 "big_p" "x"))
          (exE ["y"] (imp (allE ["x", "z"] (a3 "big_q" "x" "y" "z")) (neg (allE ["z"] (conj (a1 "big_p" "z") (neg (a3 "big_q" "y" "y" "z")))))))
    , Just $ lam "hp" (N.Pair (c "dom") (lams ["q", "all"] (N.App (p2 (N.App (v "all") (c "dom"))) (apps (v "q") [c "dom", c "dom"]))))
    )
  , ( "SYN392+1", classical, props ["p1", "p2"], []
    , iff (iff (c "p1") (c "p2")) (conj (disj (c "p2") (neg (c "p1"))) (disj (neg (c "p2")) (c "p1")))
    , Just $ N.Pair
        (lam "e" (N.Pair (lam "u" (N.App (p2 (v "u")) (lam "h1" (N.App (p1 (v "u")) (N.App (p1 (v "e")) (v "h1"))))))
                         (lam "u" (N.App (p1 (v "u")) (lam "h2" (N.App (p2 (v "u")) (N.App (p2 (v "e")) (v "h2"))))))))
        (lam "d" (N.Pair (lam "h1" (dne (lam "n2" (N.App (p1 (v "d")) (N.Pair (v "n2") (lam "n1" (N.App (v "n1") (v "h1"))))))))
                         (lam "h2" (dne (lam "n1" (N.App (p2 (v "d")) (N.Pair (lam "n2" (N.App (v "n2") (v "h2"))) (v "n1"))))))))
    )
  , ( "SYN410+1", intuitionistic, dom : preds 2 ["f"], []
    , imp (allE ["x", "y"] (a2 "f" "x" "y")) (exE ["u", "v"] (a2 "f" "u" "v"))
    , Just $ lam "h" (N.Pair (c "dom") (N.Pair (c "dom") (apps (v "h") [c "dom", c "dom"])))
    )
  , ( "SYN412+1", intuitionistic, preds 2 ["f"], []
    , neg (exE ["x"] (allE ["y"] (iff (a2 "f" "x" "y") (neg (a2 "f" "x" "x")))))
    , Just $
        let i = N.App (p2 (v "e")) (p1 (v "e"))
            nf = lam "h" (apps (p1 i) [v "h", v "h"])
        in lam "e" (N.App nf (N.App (p2 i) nf))
    )
  , ( "SYN415+1", intuitionistic, preds 1 ["f"], []
    , iff (conj (exE ["x"] (a1 "f" "x")) (allE ["y", "z"] (imp (conj (a1 "f" "y") (a1 "f" "z")) (eqE (v "y") (v "z")))))
          (exE ["u"] (conj (a1 "f" "u") (allE ["v"] (imp (a1 "f" "v") (eqE (v "u") (v "v"))))))
    , Just $
        let x0 = p1 (p1 (v "h"))
            motive = lams ["m", "n", "eq"] (imp (eqE (v "m") (v "z")) (eqE (v "n") (v "z")))
        in N.Pair
             (lam "h" (N.Pair x0 (N.Pair (p2 (p1 (v "h"))) (lams ["v", "fv"] (apps (p2 (v "h")) [x0, v "v", N.Pair (p2 (p1 (v "h"))) (v "fv")])))))
             (lam "h" (N.Pair (N.Pair (p1 (v "h")) (p1 (p2 (v "h"))))
                (lams ["y", "z", "p"] (N.App (N.Idpeel motive (apps (p2 (p2 (v "h"))) [v "y", p1 (v "p")]) (lams ["a", "q"] (v "q")))
                                             (apps (p2 (p2 (v "h"))) [v "z", p2 (v "p")])))))
    )
  , ( "SYN726+1", classical, preds 2 ["p", "q"], []
    , disj (imp (conj (trans2 "p") (conj (trans2 "q") (conj (allE ["x", "y"] (imp (a2 "q" "x" "y") (a2 "q" "y" "x")))
                                                                 (allE ["x", "y"] (disj (a2 "p" "x" "y") (a2 "q" "x" "y"))))))
                (allE ["x", "y"] (a2 "p" "x" "y")))
           (allE ["x", "y"] (a2 "q" "x" "y"))
    , Just $
        let pt = p1 (v "hh")
            qt = p1 (p2 (v "hh"))
            qs = p1 (p2 (p2 (v "hh")))
            pq = p2 (p2 (p2 (v "hh")))
            notqToP s t n = dne (lam "np0" (N.App (apps pq [s, t]) (N.Pair (v "np0") n)))
            a = v "a"
            b = v "b"
            x = v "x"
            y = v "y"
            qxy = dne (lam "n0" (N.App (apps pq [x, y]) (N.Pair (v "np") (v "n0"))))
            qxa = dne (lam "nqxa" (N.App (v "np") (apps pt [x, a, y, N.Pair (notqToP x a (v "nqxa"))
                    (notqToP a y (lam "qay" (N.App (v "nqxa") (apps qt [x, y, a, N.Pair qxy (v "qay")]))))])))
            qax = apps qs [x, a, qxa]
            pxb = notqToP x b (lam "qxb" (N.App (v "nq") (apps qt [a, x, b, N.Pair qax (v "qxb")])))
            pby = notqToP b y (lam "qby" (N.App (v "nq") (apps qt [a, x, b, N.Pair qax (apps qt [x, y, b, N.Pair qxy (apps qs [b, y, v "qby"])])])))
            pxy = dne (lam "np" (N.App (v "np") (apps pt [x, b, y, N.Pair pxb pby])))
        in lam "u" (N.App (p2 (v "u")) (lams ["a", "b"] (dne (lam "nq" (N.App (p1 (v "u")) (lams ["hh", "x", "y"] pxy))))))
    )
  , ( "SYN928+1", intuitionistic, dom : preds 1 ["p"], []
    , imp (allE ["x"] (a1 "p" "x")) (exE ["x"] (a1 "p" "x"))
    , Just $ lam "h" (N.Pair (c "dom") (N.App (v "h") (c "dom")))
    )
  , ( "SYN950+1", classical, preds 1 ["p", "q"], [], goal950 "y", Just term950 )
  , ( "SYN954+1", classical, preds 1 ["p", "q"], [], goal950 "z", Just term950 )
  , ( "SYN965+1", classical, dom : preds 2 ["p"], []
    , exE ["z"] (allE ["x"] (exE ["y"] (conj (imp (a2 "p" "y" "x") (exE ["w"] (a2 "p" "w" "y")))
                                              (imp (conj (a2 "p" "z" "y") (a2 "p" "y" "z")) (a2 "p" "y" "x")))))
    , Just $ N.Pair (c "dom") (lam "x" (dne (lam "k" (N.App (v "k") (N.Pair (v "x") (N.Pair (lam "h" (N.Pair (v "x") (v "h")))
               (lam "cc" (absurd (N.App (v "k") (N.Pair (c "dom") (N.Pair (lam "h2" (N.Pair (v "x") (p2 (v "cc")))) (lam "e" (p1 (v "cc"))))))))))))))
    )
  , ( "SYN967+1", classical, preds 1 ["p", "q"], [], goal950 "y", Just term950 )
  , ( "SYN977+1", intuitionistic, props ["a", "b"], []
    , disj (iff (c "a") (c "b")) (disj (c "a") (c "b"))
    , Just $ lam "u" (N.App (p2 (v "u")) (lam "w" (N.App (p1 (v "u")) (N.Pair (lam "ha" (efq (N.App (p1 (v "w")) (v "ha"))))
                                                                             (lam "hb" (efq (N.App (p2 (v "w")) (v "hb"))))))))
    )
  ]
  where
    classical = QT.Classical
    intuitionistic = QT.Intuitionistic
    vn = llmVarName
    anon = N.VarName '_' 0
    v = N.Var . vn
    c = N.Con . TL.pack
    lam s = N.Lam (vn s)
    lams ss b = foldr lam b ss
    apps = foldl N.App
    p1 = N.Proj N.Fst
    p2 = N.Proj N.Snd
    idf = lam "t" (v "t")
    allE ss b = foldr (\s -> N.Pi (vn s) N.Entity) b ss
    exE ss b = foldr (\s -> N.Sigma (vn s) N.Entity) b ss
    imp = N.Pi anon
    conj = N.Sigma anon
    neg a = imp a N.Bot
    disj a b = neg (conj (neg a) (neg b))
    iff a b = conj (imp a b) (imp b a)
    eqE = N.Eq N.Entity
    dne = N.App (c " dne ")
    efq = N.App (c " efq ")
    absurd t = dne (lam "absurd" t)
    a1 f x = N.App (c f) (v x)
    a2 f x y = apps (c f) [v x, v y]
    a3 f x y z = apps (c f) [v x, v y, v z]
    f2 x y = apps (c "big_f") [x, y]
    props = map (\n -> (TL.pack n, N.Type))
    preds k = map (\n -> (TL.pack n, foldr (\_ t -> N.Pi anon N.Entity t) N.Type [1 .. k :: Int]))
    dom = (TL.pack "dom", N.Entity)
    trans2 r = allE ["x", "y", "z"] (imp (conj (a2 r "x" "y") (a2 r "y" "z")) (a2 r "x" "z"))
    phi325 x y = imp (imp (imp (a2 "big_f" x x) (a2 "big_f" y y)) (conj (a2 "big_f" x y) (a1 "big_g" x))) (a1 "big_g" y)
    phi331 x y z = imp (f2 x z) (imp (f2 y z) (imp (iff (f2 x y) (f2 z z)) (imp (disj (f2 y x) (f2 z z)) (disj (f2 z x) (f2 z y)))))
    phi336 x y1 y2 z = imp (f2 x z) (imp (f2 y1 z) (imp (f2 y2 z) (imp (f2 y1 x) (f2 z y2))))
    phi352 x1 x2 y1 y2 z = imp (f2 x1 x2) (imp (imp (f2 y1 y2) (disj (f2 x2 z) (f2 y2 z)))
                             (imp (imp (imp (f2 y1 y2) (iff (f2 x2 z) (f2 y1 z))) (f2 z z)) (conj (f2 y1 y2) (iff (f2 y1 z) (f2 y2 z)))))
    goal950 bound = allE ["a", "b"] (imp (allE [bound] (imp (a1 "q" bound) (a1 "p" bound)))
                                         (exE ["x"] (conj (imp (a1 "p" "x") (a1 "p" "a")) (imp (a1 "q" "x") (a1 "p" "b")))))
    term950 = lams ["a", "b", "h"] (dne (lam "k" (N.App (v "k") (N.Pair (v "a") (N.Pair idf (lam "qa"
                (absurd (N.App (v "k") (N.Pair (v "b") (N.Pair (lam "w" (apps (v "h") [v "a", v "qa"])) (N.App (v "h") (v "b"))))))))))))

-- | Names become VarName 'v' n, so they never clash with the anonymous binder.
llmVarName :: String -> N.VarName
llmVarName s = N.VarName 'v' (foldl (\h ch -> (h * 131 + fromEnum ch) `mod` 1000000007) 7 s)

-- | Converts a case to de Bruijn indices; Nothing if a name is unbound, which
-- toDeBruijn reports by leaving an error constant in the term.
llmSampleQuery :: [(DTT.ConName, N.Preterm)] -> [(String, N.Preterm)] -> N.Preterm -> N.Preterm
               -> Maybe (DTT.ProofSearchQuery, DTT.Preterm)
llmSampleQuery sig ctx goal term =
  let names = map (llmVarName . fst) ctx
      ctx' = zipWith (\i (_, t) -> N.toDeBruijn (drop (i + 1) names) t) [0 ..] ctx
      sig' = [(n, N.toDeBruijn [] t) | (n, t) <- sig]
      goal' = N.toDeBruijn names goal
      term' = N.toDeBruijn names term
      unbound = any (TL.isPrefixOf (TL.pack "Error in toDeBruijn")) (concatMap termConstants (goal' : term' : ctx' ++ map snd sig'))
  in if unbound then Nothing else Just (DTT.ProofSearchQuery sig' ctx' goal', term')

waniTermLlmSampleMain :: IO ()
waniTermLlmSampleMain = forM_ llmSampleCases $ \(name, logic, sig, ctx, goal, mTerm) -> case mTerm of
  Nothing -> putStrLn (name ++ "\n  no term written")
  Just term -> case llmSampleQuery sig ctx goal term of
    Nothing -> putStrLn (name ++ "\n  unbound variable name")
    Just (query, term') -> runLlmCase logic 15 (name ++ " (" ++ show logic ++ ")", query, term')

main :: IO ()
main = do
  rawArgs <- getArgs
  case rawArgs of
    ("--prove-all":rest) -> proveAllMain rest
    ("--wani-term-roundtrip":rest) -> waniTermRoundtripMain rest
    ["--wani-term-cases"] -> waniTermCasesMain
    ["--wani-term-soundness"] -> waniTermSoundnessMain
    ["--llm-term-selftest"] -> LlmTerm.llmTermSelfTest
    ("--llm-build":rest) -> llmBuildMain rest
    ["--wani-term-llm-cases"] -> waniTermLlmCasesMain
    ["--wani-term-llm-sample"] -> waniTermLlmSampleMain
    _ -> trainAndEvaluate rawArgs

trainAndEvaluate :: [String] -> IO ()
trainAndEvaluate rawArgs = do
  let (reuseDir, args0) = takeReuseOption rawArgs
      saveSearchLogs = "--searchlog" `elem` args0
      args = filter (/= "--searchlog") args0

  -- コマンドライン引数のパース
  -- Usage: jsem-train-eval-exe [--reuse <dir>] jsemDataPath biDirectional embDim hiddenSize layers bias lr batchSize epochs maxDepth [threshold] [topK]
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
          [ "Usage: jsem-train-eval-exe jsemDataPath biDirectional embDim hiddenSize layers bias lr batchSize epochs maxDepth [threshold] [topK]"
          , ""
          , "Example: jsem-train-eval-exe jsemProblemData.bin False 256 256 1 False 5.0e-4 32 10 9"
          , "Example (with topK and threshold): jsem-train-eval-exe jsemProblemData.bin False 256 256 1 False 5.0e-4 32 10 9 2000 5"
          , ""
          , "Arguments:"
          , "  jsemDataPath  : String - Path to JSeMProblemData binary file (created by collectTypeCheckTrees-exe)"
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
          ]
  
  putStrLn "=== JSeM Train & Evaluate ==="
  putStrLn ""
  
  -- ============================================
  -- Phase 1: JSeMProblemDataの読み込み
  -- ============================================
  putStrLn "=== Phase 1: Loading JSeMProblemData ==="
  putStrLn $ "Loading from: " ++ jsemDataPath
  
  -- ディレクトリかファイルかを判定
  isDir <- doesDirectoryExist jsemDataPath
  if isDir
    then putStrLn "Detected directory: loading per-file data..."
    else putStrLn "Detected file: loading all-in-one data..."
  
  allProblems <- loadJSeMProblemsFromFile jsemDataPath
  
  putStrLn $ "Loaded " ++ show (length allProblems) ++ " JSeM problems"
  let loadedJSeMCount = Set.size $ Set.fromList $ map jspJsemId allProblems
  putStrLn $ "Loaded JSeM count (unique ID): " ++ show loadedJSeMCount

  -- 推論問題を持つ問題のみ抽出
  let problemsWithQuery = filter (not . null . jspInferenceQuery) allProblems
  putStrLn $ "Problems with inference query: " ++ show (length problemsWithQuery)
  
  -- ============================================
  -- Phase 2: データの前処理と分割
  -- ============================================
  putStrLn ""
  putStrLn "=== Phase 2: Preprocessing and Splitting Data ==="
  
  let delimiterToken = Eo
      isIncludeF = False
      isOnlyBackwardRules = True
  
  -- JSeM問題単位で分割（分類モデル学習元 / 証明探索評価用）
  (modelSourceProblems, proofSearchTestProblems) <- splitJSeMProblems problemsWithQuery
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
      wordList = concatMap (getConstantSymbolsFromJudgment . fst) dataset
      frequentWords = getFrequentConstantSymbols wordList
      wordMap = buildWordMap frequentWords
      -- トークン列に変換
      constructorData = map (\(judgment, _) -> splitJudgment judgment wordMap delimiterToken) dataset
      ruleList = map snd dataset
  
  putStrLn $ "Filtered to " ++ show (length dataset) ++ " pairs (backward rules only)"
  
  -- 規則の出現回数をカウントして表示
  let countedRules = countRule ruleList
  putStrLn $ "Rule distribution: " ++ show countedRules
  
  -- 学習データ（Token, RuleLabel）を分割
  splitedData <- splitByLabel (zip constructorData ruleList)
  (trainData, validData, testData) <- smoothData splitedData threshold
  
  putStrLn $ "Training data (judgment-rule pairs): " ++ show (length trainData)
  putStrLn $ "Validation data (judgment-rule pairs): " ++ show (length validData)
  putStrLn $ "Test data (judgment-rule pairs): " ++ show (length testData)
  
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

  currentTime <- getZonedTime
  let timeString = Time.formatTime Time.defaultTimeLocale "%Y-%m-%d_%H-%M-%S" (zonedTimeToLocalTime currentTime)
      folderName = "jsem_bi" ++ show biDirectional ++ "_s" ++ show numberOfBatch ++
                   "_lr" ++ show (asValue learningRate :: Float) ++ "_i" ++ show embDim ++
                   "_h" ++ show hiddenSize ++ "_layer" ++ show numOfLayers
      baseFolderPath = "jsemResults" </> folderName </> timeString
      topKDirName = case topK of
        Nothing -> "topk_nothing"
        Just k -> "topk_" ++ show k
      newFolderPath = baseFolderPath </> topKDirName

  createDirectoryIfMissing True newFolderPath


  -- Record what produced this directory. Without it the hyperparameters can
  -- only be guessed back from the directory name, which does not carry bias,
  -- epochs or threshold, and nothing records which model was evaluated.
  let jstr s = "\"" ++ s ++ "\""
      jmaybe = maybe "null" show
      configJson = unlines
        [ "{"
        , "  " ++ jstr "reusedModel"   ++ ": " ++ maybe "null" jstr reuseDir ++ ","
        , "  " ++ jstr "jsemDataPath"  ++ ": " ++ jstr jsemDataPath ++ ","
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
        , "  " ++ jstr "topK"          ++ ": " ++ jmaybe topK ++ ","
        , "  " ++ jstr "runAt"         ++ ": " ++ jstr timeString
        , "}"
        ]
  writeFile (newFolderPath </> "config.json") configJson
  putStrLn $ "Run config saved to: " ++ (newFolderPath </> "config.json")
  -- With --reuse the model is taken from an earlier run, so training and
  -- saving are skipped and only the proof search evaluation is redone.
  (modelFileName, frequentWordsFileName) <- case reuseDir of
    Just d -> do
      putStrLn ""
      putStrLn "=== Phase 3-4: Skipped (reusing an existing model) ==="
      putStrLn $ "Reusing model from: " ++ d
      return (d </> "seq-class.model", d </> "frequentWords.bin")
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

      (trainedModel, lossesPair, frequentWords') <- trainModel device hyperParams trainData validData biDirectional iter numberOfBatch learningRate frequentWords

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
          frequentWordsFileName = newFolderPath </> "frequentWords.bin"
          graphFileName = newFolderPath </> "graph-seq-class.png"
          (losses, validLosses) = unzip lossesPair
          learningCurveTitle = "JSeM: bi=" ++ show biDirectional ++ " h=" ++ show hiddenSize

      saveParams trainedModel modelFileName
      B.writeFile frequentWordsFileName (encode frequentWords')
      drawLearningCurve graphFileName learningCurveTitle [("training", reverse losses), ("validation", reverse validLosses)]

      putStrLn $ "Model saved to: " ++ modelFileName
      putStrLn $ "FrequentWords saved to: " ++ frequentWordsFileName
      putStrLn $ "Learning curve saved to: " ++ graphFileName

      -- 以降の成果物保存場所の案内
      putStrLn $ "Proof trees will be saved under: " ++ (newFolderPath </> "proofTrees")
      putStrLn $ "Queries will be saved under:     " ++ (newFolderPath </> "queries")

      -- テストデータに対する予測評価（分類精度）
      evalResult <- evaluateModel device trainedModel testData biDirectional
      saveEvaluationReport newFolderPath evalResult allLabels
      putStrLn $ "Classification Accuracy: " ++ show (erAccuracy evalResult)
      return (modelFileName, frequentWordsFileName)
  
  -- ============================================
  -- Phase 5: 証明探索による速度評価（時間制限 30000/60000/90000 を試す）
  -- ============================================
  putStrLn ""
  putStrLn "=== Phase 5: Proof Search Speed Evaluation ==="

  -- モデルを一度ロード（各ループでNeuralWani関数は再構築）
  putStrLn "Loading saved model..."
  emptyModel <- sample hyperParams
  loadedModel <- loadParams emptyModel modelFileName
  frequentWordsEither <- decode <$> B.readFile frequentWordsFileName
  loadedFrequentWords <- case frequentWordsEither of
    Left err -> error $ "Failed to decode frequentWords: " ++ show err
    Right ws -> return ws
  let loadedWordMap = buildWordMap loadedFrequentWords
  putStrLn "Model loaded successfully."

  -- テスト問題に対して証明探索を実行（クエリと証明木も保存）
  let maxTestCases = 50  -- 最大テストケース数
      timeLimits = [30000, 60000, 90000]

  -- Reuse the very test cases of the run being reused, otherwise the
  -- freshly shuffled split would not be comparable with it.
  testCases <- case reuseDir of
    Nothing -> return $ take maxTestCases proofSearchTestProblems
    Just d -> do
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

  forM_ timeLimits $ \timeLimit -> do
    putStrLn ""
    putStrLn $ "--- Time limit: " ++ show timeLimit ++ " ms ---"
    
    -- 各時間制限ごとに新しいNeuralWani関数を構築（キャッシュをリセット）
    putStrLn "Building fresh NeuralWani function (with empty cache)..."
    let neuralWaniFunc = buildNeuralWani device loadedModel loadedWordMap biDirectional topK delimiterToken

    let proverConfig = ProverConfig
          { cfgMaxDepth = maxDepth
          , cfgMaxTime = timeLimit
          }
        evalOutputDir = newFolderPath </> ("eval_T" ++ show timeLimit)

    createDirectoryIfMissing True newFolderPath
    createDirectoryIfMissing True evalOutputDir
    putStrLn $ "Prover config: maxDepth=" ++ show maxDepth ++ ", maxTime=" ++ show timeLimit
    putStrLn $ "Running " ++ show (length testCases) ++ " test cases..."
    putStrLn ""

    evalResults <- forM (zip [1..] testCases) $ \(idx :: Int, problem) -> do
      putStr $ "Test " ++ show idx ++ " [" ++ jspJsemId problem ++ "]... "
      let mSearchLogDir = if saveSearchLogs then Just (evalOutputDir </> "searchLogs") else Nothing
      result <- try $ evaluateOneProblem proverConfig neuralWaniFunc evalOutputDir mSearchLogDir idx problem
      case result of
        Right (Just r) -> do
          putStrLn $ "Normal: " ++ TL.unpack (formatTimeNominal (pseNormalTime r)) ++
                     " (" ++ (if pseNormalSuccess r then "OK" else "FAIL") ++ ")" ++
                     ", Neural: " ++ TL.unpack (formatTimeNominal (pseNeuralTime r)) ++
                     " (" ++ (if pseNeuralSuccess r then "OK" else "FAIL") ++ ")"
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

    -- TeXレポートを出力（evaluate/Main.hs を参考に構成）
    let sessionId = "D" ++ show (cfgMaxDepth proverConfig) ++ "T" ++ show (cfgMaxTime proverConfig) ++ "_" ++ timeString
    writeTexReportJSeM evalOutputDir proverConfig sessionId successfulResults
  
  putStrLn ""
  putStrLn "=== Done ==="
  putStrLn $ "All results saved to: " ++ newFolderPath
