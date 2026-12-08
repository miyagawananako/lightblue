{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE RecordWildCards #-}

module DTS.Prover.NeuralWani.Forward where

import GHC.Generics                   --base
import Data.Ord (Down(..))
import qualified Data.List as List
import qualified DTS.QueryTypes as QT
import qualified DTS.DTTdeBruijn as U
import qualified DTS.Prover.Wani.BackwardRules as BR

--hasktorch関連のインポート
import Torch.Tensor       (Tensor(..),asValue,reshape, shape, asTensor, toDevice, select)
import Torch.Device       (Device(..),DeviceType(..))
import Torch.Functional   (Dim(..), embedding', logSoftmax, cat, mulScalar)
import Torch.NN           (Parameter,Parameterized,Randomizable,sample)
import Torch.Autograd     (makeIndependent,toDependent)
import Torch.TensorFactories (zeros')
import Torch.Tensor.TensorFactories (randIO', randnIO')
import Torch.Layer.Linear (LinearHypParams(..),LinearParams,linearLayer)
import qualified Torch.Functional.Internal as I

--プロジェクト固有のモジュール
import DTS.Prover.NeuralWani.SplitJudgment (Token(..), splitJudgment, DelimiterToken(..))

-- | ニューラルネットワークのハイパーパラメータを定義するデータ型
data HypParams = HypParams {
  dev :: Device,           -- ^ 使用するデバイス
  bi_directional :: Bool,  -- ^ 双方向LSTMを使用するかどうか
  emb_dim :: Int,          -- ^ 埋め込み層の次元数
  has_bias :: Bool,        -- ^ バイアスを使用するかどうか
  proj_size :: Maybe Int,  -- ^ 投影サイズ（オプション）
  vocab_size :: Int,       -- ^ 語彙サイズ
  num_layers :: Int,       -- ^ LSTMの層数
  hidden_size :: Int,      -- ^ 隠れ層のサイズ
  num_rules :: Int         -- ^ 規則の数
  } deriving (Eq, Show)

-- | ニューラルネットワークのパラメータを定義するデータ型
data Params = Params {
  -- | In the order of torch.nn.LSTM's flat weights, which the fused kernel
  -- takes: per layer, per direction, w_ih, w_hh and (with bias) b_ih, b_hh.
  lstm_weights :: [Parameter],
  w_emb :: Parameter,         -- ^ 埋め込み層のパラメータ
  mlp_params :: LinearParams  -- ^ 全結合層のパラメータ
  } deriving (Show, Generic)

instance Parameterized Params

-- | Paramsを初期化するためのRandomizableインスタンス
-- ハイパーパラメータに基づいてモデルのパラメータをランダムに初期化します
instance Randomizable HypParams Params where
  sample HypParams{..} = do
    case proj_size of
      Just _ -> ioError $ userError "proj_size is not supported by the fused LSTM"
      Nothing -> return ()
    let d = if bi_directional then 2 else 1
        h = hidden_size
        -- torch.nn.LSTM's initialisation
        bound = 1 / sqrt (fromIntegral h) :: Float
        uniform s = makeIndependent . mulScalar bound . (\t -> 2 * t - 1) =<< randIO' dev s
        shapesOf inDim = [[4 * h, inDim], [4 * h, h]] ++ (if has_bias then [[4 * h], [4 * h]] else [])
        shapes = concat [ concat (replicate d (shapesOf inDim))
                        | l <- [0 .. num_layers - 1]
                        , let inDim = if l == 0 then emb_dim else d * h ]
    Params
      <$> mapM uniform shapes
      <*> (makeIndependent =<< randnIO' dev [vocab_size, emb_dim])
      <*> sample (LinearHypParams dev has_bias (d * hidden_size) num_rules)

-- | 系列ごとの各規則の対数確率 <batch, num_rules> を、入力と同じ順で返す
forwardBatch :: Device -> Params -> Bool -> [[Token]] -> Tensor
forwardBatch device Params{..} bi_directional tokenss =
  let d = if bi_directional then 2 else 1
      weights = map toDependent lstm_weights
      hasBias = length (shape (weights !! 2)) == 1
      numLayers = length weights `div` (d * (if hasBias then 4 else 2))
      hiddenSize = shape (weights !! 1) !! 1
      -- A packed sequence wants its sequences longest first.
      order = List.sortOn (Down . length . snd) (zip [0 :: Int ..] tokenss)
      steps = List.transpose (map snd order)
      packed = toDevice device $ asTensor (map fromEnum (concat steps) :: [Int])
      batchSizes = asTensor (map length steps :: [Int])
      n = length tokenss
      h0 = toDevice device $ zeros' [d * numLayers, n, hiddenSize]
      input = embedding' (toDependent w_emb) packed
      -- cuDNN can only backpropagate through an RNN run in training mode;
      -- with no dropout that mode changes nothing else.
      (_, hn, _) = I.lstm' input batchSizes [h0, h0] weights hasBias numLayers 0 True bi_directional
      lastLayer = [ select 0 i hn | i <- [d * (numLayers - 1) .. d * numLayers - 1] ]
      sortedOutput = cat (Dim 1) lastLayer
      backToInputOrder = toDevice device $ asTensor (map snd (List.sortOn fst (zip (map fst order) [0 :: Int ..])))
      output = linearLayer mlp_params (I.indexSelect sortedOutput 0 backToInputOrder)
  in if any null tokenss
       then error "forwardBatch: empty token sequence"
       else logSoftmax (Dim 1) output

-- | 一つのトークン列の各規則の対数確率 <1, num_rules>
forward :: Device -> Params -> [Token] -> Bool -> Tensor
forward device params tokens bi_directional = forwardBatch device params bi_directional [tokens]

-- | Judgmentから規則を予測する関数
-- forward関数とsplitJudgment関数を活用して、Judgmentから規則を予測します
--
-- 引数：
-- * device - 使用するデバイス（CPU/GPU）
-- * params - モデルのパラメータ
-- * judgment - 予測対象のJudgment
-- * bi_directional - 双方向LSTMを使用するかどうか
-- * topK - 取得する上位件数（`Nothing` の場合は全件）
-- * delimiterToken - 区切り用トークンの種類（splitJudgmentに必要）
--
-- 戻り値：
-- * 予測された規則のリスト（確率の高い順にソート済み、BR.RuleLabel）
predictRule :: Device -> Params -> U.Judgment -> Bool -> Maybe Int -> DelimiterToken -> [BR.RuleLabel]
predictRule device params judgment bi_directional topK delimiterToken =
  -- Judgmentをトークン列に変換
  let tokens = splitJudgment judgment delimiterToken
      -- forward関数を呼び出して予測確率テンソルを取得
      output' = forward device params tokens bi_directional
      -- テンソルから値を取得（形状は[1, num_rules]）
      numRules = case shape output' of
        [_, n] -> n
        [n] -> n
        _      -> error $ "Unexpected output shape: " ++ show (shape output')
      flat = reshape [numRules] output'
      probs = asValue flat :: [Float]
      indexedProbs = zip [0..] probs
      sortedIndexedProbs = List.sortOn (Down . snd) indexedProbs
      topKIndexedProbs = maybe sortedIndexedProbs (`take` sortedIndexedProbs) topK
      -- インデックスを規則に変換（BR.RuleLabelとして）
      predictedRules = map (\(idx, _) -> toEnum idx :: BR.RuleLabel) topKIndexedProbs
  in predictedRules

