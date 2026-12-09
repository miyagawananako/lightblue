{-# LANGUAGE OverloadedStrings, ScopedTypeVariables #-}
-- | Problems and proof terms written by a language model as S-expressions with named
-- variables (the syntax in the generation prompt), read into DTT in the forms Wani
-- builds its own proofs with, so that Wani can rebuild its proof tree from the term.
module LlmTerm
  ( LlmProblem(..)
  , Elaborated(..)
  , readProblems
  , elaborateProblem
  , fillEquations
  , checkWellFormed
  , llmTermSelfTest
  ) where

import Control.Monad (foldM, forM, forM_, unless, when)
import Control.Monad.Except (ExceptT, runExceptT, throwError)
import Control.Monad.IO.Class (liftIO)
import Control.Exception (evaluate, try, SomeException)
import Data.List (elemIndex)
import qualified Data.Aeson as Aeson
import Data.Aeson ((.:))
import qualified Data.ByteString.Lazy.Char8 as BLC
import qualified Data.Text.Lazy as TL
import System.Timeout (timeout)
import Text.Parsec (between, char, eof, many, many1, noneOf, parse, spaces, (<|>))
import Text.Parsec.String (Parser)
import qualified DTS.DTTdeBruijn as DTT
import qualified DTS.QueryTypes as QT
import qualified DTS.Prover.Wani.Prove as Prove
import qualified Interface.Text as IText
import qualified Interface.Tree as I
import qualified ListT

data LlmProblem = LlmProblem
  { lpName        :: String
  , lpDescription :: String
  , lpLogic       :: String
  , lpSignature   :: [(String, String)]
  , lpContext     :: [(String, String)]   -- ^ first hypothesis first
  , lpGoal        :: String
  , lpTerm        :: String
  }

instance Aeson.FromJSON LlmProblem where
  parseJSON = Aeson.withObject "problem" $ \o -> LlmProblem
    <$> o .: "name" <*> o .: "description" <*> o .: "logic"
    <*> o .: "signature" <*> o .: "context" <*> o .: "goal" <*> o .: "term"

-- | One JSON object per line; a line that does not decode is kept as its error.
readProblems :: FilePath -> IO [Either String LlmProblem]
readProblems path =
  map Aeson.eitherDecode . filter (not . BLC.null) . BLC.lines <$> BLC.readFile path

data Elaborated = Elaborated
  { elLogic :: QT.LogicSystem
  , elQuery :: DTT.ProofSearchQuery
  , elTerm  :: DTT.Preterm
  }

-- ============================================
-- S-expressions
-- ============================================

data SExpr = Atom String | List [SExpr] deriving (Eq)

instance Show SExpr where
  show (Atom a) = a
  show (List xs) = "(" ++ unwords (map show xs) ++ ")"

parseSExpr :: String -> Either String SExpr
parseSExpr s = either (Left . show) Right $ parse (spaces *> sexpr <* eof) "" s
  where
    sexpr :: Parser SExpr
    sexpr = (list <|> atom) <* spaces
    list = List <$> between (char '(' *> spaces) (char ')') (many sexpr)
    atom = Atom <$> many1 (noneOf "() \t\r\n")

keywords :: [String]
keywords =
  [ "type", "entity", "false", "true", "pi", "forall", "->", "sigma", "exists", "and"
  , "or", "not", "iff", "=", "lam", "pair", "fst", "snd", "unit", "inl", "inr", "case"
  , "efq", "dne", "refl", "sym", "trans", "rewrite" ]

-- ============================================
-- Names and types in scope
-- ============================================

-- | The type of a binder is relative to the binders after it, as in a DTT context.
data Binder = Binder (Maybe String) (Maybe DTT.Preterm)

data Env = Env
  { envSig      :: [(String, DTT.Preterm)]
  , envBinders  :: [Binder]               -- ^ innermost first, so index = de Bruijn index
  }

bind :: Maybe String -> Maybe DTT.Preterm -> Env -> Env
bind x t env = env { envBinders = Binder x t : envBinders env }

lookupName :: Env -> String -> Either String DTT.Preterm
lookupName env x
  | x `elem` keywords = Left ("keyword used as a name: " ++ x)
  | Just i <- elemIndex (Just x) [n | Binder n _ <- envBinders env] = Right (DTT.Var i)
  | Just _ <- lookup x (envSig env) = Right (DTT.Con (TL.pack x))
  | otherwise = Left ("unknown name: " ++ x)

-- | Only the shapes the conversion needs: variables, constants, applications, projections.
typeOf :: Env -> DTT.Preterm -> Maybe DTT.Preterm
typeOf env t = case t of
  DTT.Var i -> case drop i (envBinders env) of
    Binder _ (Just ty) : _ -> Just (DTT.shiftIndices ty (i + 1) 0)
    _ -> Nothing
  DTT.Con c -> lookup (TL.unpack c) (envSig env)
  DTT.App f x -> case typeOf env f of
    Just (DTT.Pi _ b) -> Just (instantiate b x)
    _ -> Nothing
  DTT.Proj DTT.Fst m -> case typeOf env m of
    Just (DTT.Sigma a _) -> Just a
    _ -> Nothing
  DTT.Proj DTT.Snd m -> case typeOf env m of
    Just (DTT.Sigma _ b) -> Just (instantiate b (DTT.Proj DTT.Fst m))
    _ -> Nothing
  _ -> Nothing

-- | b[x/0] for b under one binder, lowering the indices above it as betaReduce does
-- (the type checker's subst alone leaves them one too high).
instantiate :: DTT.Preterm -> DTT.Preterm -> DTT.Preterm
instantiate b x = DTT.betaReduce $ DTT.shiftIndices (DTT.subst b (DTT.shiftIndices x 1 0) 0) (-1) 0

-- ============================================
-- Types
-- ============================================

convType :: Env -> SExpr -> Either String DTT.Preterm
convType env e = case e of
  Atom "type" -> Right DTT.Type
  Atom "entity" -> Right DTT.Entity
  Atom "false" -> Right DTT.Bot
  Atom "true" -> Right DTT.Top
  Atom x -> lookupName env x
  List [Atom q, Atom x, a, b] | q `elem` ["pi", "forall"] -> binder DTT.Pi x a b
  List [Atom q, Atom x, a, b] | q `elem` ["sigma", "exists"] -> binder DTT.Sigma x a b
  List (Atom "->" : as@(_:_:_)) -> nondependent DTT.Pi env as
  List (Atom "and" : as@(_:_:_)) -> nondependent DTT.Sigma env as
  List [Atom "or", a, b] -> DTT.Disj <$> convType env a <*> convType env b
  List [Atom "not", a] -> (\a' -> DTT.Pi a' DTT.Bot) <$> convType env a
  List [Atom "iff", a, b] ->
    convType env (List [Atom "and", List [Atom "->", a, b], List [Atom "->", b, a]])
  List [Atom "=", s, t] -> DTT.Eq DTT.Entity <$> convType env s <*> convType env t
  -- An existential witness such as (fst h) can appear inside a type.
  List [Atom p, _] | p `elem` ["fst", "snd"] -> fst <$> elab env e Nothing
  List (Atom f : args) | f `notElem` keywords -> do
    f' <- lookupName env f
    fst <$> foldM argument (f', typeOf env f') args
  _ -> Left ("not a type: " ++ show e)
  where
    binder k x a b = do
      a' <- convType env a
      unless (a' == DTT.Entity) $ Left ("quantification over other than entity: " ++ show e)
      k a' <$> convType (bind (Just x) (Just a') env) b
    -- A lam is only an argument of a higher-order constant, which gives its binder's type.
    argument (g, gt) arg = do
      arg' <- case (arg, gt) of
        (List (Atom "lam" : _), Just (DTT.Pi a@(DTT.Pi _ _) _)) -> etaReduce <$> predicate env a arg
        (List (Atom "lam" : _), _) -> Left ("lam where no predicate is expected: " ++ show arg)
        _ -> convType env arg
      Right (DTT.App g arg', case gt of Just (DTT.Pi _ r) -> Just (instantiate r arg'); _ -> Nothing)

-- | A type of the given predicate type, written as a lam (nested for more arguments).
predicate :: Env -> DTT.Preterm -> SExpr -> Either String DTT.Preterm
predicate env (DTT.Pi a r) (List [Atom "lam", Atom x, b]) = DTT.Lam <$> predicate (bind (Just x) (Just a) env) r b
predicate env _ b = convType env b

-- | Wani compares terms as written, so (lam x (P x)) and P must not both occur.
etaReduce :: DTT.Preterm -> DTT.Preterm
etaReduce (DTT.Lam b) = case etaReduce b of
  DTT.App f (DTT.Var 0) | not (mentions 0 f) -> DTT.shiftIndices f (-1) 0
  b' -> DTT.Lam b'
etaReduce m = m

mentions :: Int -> DTT.Preterm -> Bool
mentions i m = case m of
  DTT.Var j -> i == j
  DTT.Lam b -> mentions (i + 1) b
  DTT.Pi a b -> mentions i a || mentions (i + 1) b
  DTT.Sigma a b -> mentions i a || mentions (i + 1) b
  _ -> any' (mentions i) m

containsLam :: DTT.Preterm -> Bool
containsLam m = case m of
  DTT.Lam _ -> True
  _ -> any' containsLam m

-- | Whether p holds of an immediate subterm.
any' :: (DTT.Preterm -> Bool) -> DTT.Preterm -> Bool
any' p = either (const True) (const False) . descend (\x -> if p x then Left () else Right x)

nondependent :: (DTT.Preterm -> DTT.Preterm -> DTT.Preterm) -> Env -> [SExpr] -> Either String DTT.Preterm
nondependent _ env [a] = convType env a
nondependent k env (a : rest) = do
  a' <- convType env a
  k a' <$> nondependent k (bind Nothing (Just a') env) rest
nondependent _ _ [] = Left "empty connective"

-- ============================================
-- Proof terms
-- ============================================

-- | Converts a proof term, checking it against the expected type where one is known
-- and inferring otherwise; the types only guide the conversion (lambdas carry no
-- annotation, and rewriting needs the type it rewrites). Wani checks the result.
elab :: Env -> SExpr -> Maybe DTT.Preterm -> Either String (DTT.Preterm, Maybe DTT.Preterm)
elab env e expected = case e of
  List [Atom "lam", Atom x, m] -> case expected of
    Just (DTT.Pi a b) -> do
      (m', _) <- elab (bind (Just x) (Just a) env) m (Just b)
      Right (DTT.Lam m', expected)
    _ -> do
      (m', _) <- elab (bind (Just x) Nothing env) m Nothing
      Right (DTT.Lam m', Nothing)
  List (Atom "pair" : ms@(_:_:_)) -> pairs ms expected
  List [Atom "fst", m] -> do
    (m', t) <- elab env m Nothing
    Right (DTT.Proj DTT.Fst m', case t of Just (DTT.Sigma a _) -> Just a; _ -> Nothing)
  List [Atom "snd", m] -> do
    (m', t) <- elab env m Nothing
    Right (DTT.Proj DTT.Snd m', case t of
      Just (DTT.Sigma _ b) -> Just (instantiate b (DTT.Proj DTT.Fst m'))
      _ -> Nothing)
  Atom "unit" -> Right (DTT.Unit, Just DTT.Top)
  List [Atom "inl", m] -> injection DTT.Fst m (case expected of Just (DTT.Disj a _) -> Just a; _ -> Nothing)
  List [Atom "inr", m] -> injection DTT.Snd m (case expected of Just (DTT.Disj _ b) -> Just b; _ -> Nothing)
  List [Atom "case", l, c, m, n] -> do
    (l', lt) <- elab env l Nothing
    c' <- convType env c
    let branch a = Just (DTT.Pi a (DTT.shiftIndices c' 1 0))
        (mt, nt) = case lt of Just (DTT.Disj a b) -> (branch a, branch b); _ -> (Nothing, Nothing)
    (m', _) <- elab env m mt
    (n', _) <- elab env n nt
    -- Wani puts the proof of the disjunction first (its unpack is unpack(L, P, M, N)).
    Right (DTT.Unpack l' (DTT.Lam (DTT.shiftIndices c' 1 0)) m' n', Just c')
  List [Atom "efq", m] -> do
    (m', _) <- elab env m (Just DTT.Bot)
    Right (DTT.App (DTT.Con " efq ") m', expected)
  List [Atom "dne", m] -> do
    (m', _) <- elab env m (fmap (\a -> DTT.Pi (DTT.Pi a DTT.Bot) DTT.Bot) expected)
    Right (DTT.App (DTT.Con " dne ") m', expected)
  List [Atom "refl", t] -> do
    t' <- convType env t
    Right (reflAt DTT.Entity t', Just (DTT.Eq DTT.Entity t' t'))
  List [Atom "sym", eq] -> do
    (_, (s, t)) <- equation eq
    Right (eqHole env t s, Just (DTT.Eq DTT.Entity t s))
  List [Atom "trans", eq1, eq2] -> do
    (_, (s, _)) <- equation eq1
    (_, (_, u)) <- equation eq2
    Right (eqHole env s u, Just (DTT.Eq DTT.Entity s u))
  List [Atom "rewrite", eq, h] -> do
    (_, (s, t)) <- equation eq
    rewriteTerm env s t h
  Atom x -> do
    v <- lookupName env x
    Right (v, typeOf env v)
  List (f : args) | not (isKeyword f) -> do
    (f', ft) <- elab env f Nothing
    foldM applyArg (f', ft) args
  _ -> Left ("not a proof term: " ++ show e)
  where
    isKeyword (Atom a) = a `elem` keywords
    isKeyword _ = False
    applyArg (f', Just (DTT.Pi a b)) arg = do
      (arg', _) <- elab env arg (Just a)
      Right (DTT.App f' arg', Just (instantiate b arg'))
    applyArg (f', _) arg = do
      (arg', _) <- elab env arg Nothing
      Right (DTT.App f' arg', Nothing)
    pairs [m] t = elab env m t
    pairs (m : rest) t = case t of
      Just (DTT.Sigma a b) -> do
        (m', _) <- elab env m (Just a)
        (n', _) <- pairs rest (Just (instantiate b m'))
        Right (DTT.Pair m' n', t)
      _ -> do
        (m', _) <- elab env m Nothing
        (n', _) <- pairs rest Nothing
        Right (DTT.Pair m' n', Nothing)
    pairs [] _ = Left "empty pair"
    injection sel m t = do
      (m', _) <- elab env m t
      Right (DTT.Iota sel m', expected)
    equation eq = do
      (eq', et) <- elab env eq Nothing
      case et of
        Just (DTT.Eq _ s t) -> Right (eq', (s, t))
        _ -> Left ("not a proof of an equation: " ++ show eq)

-- ============================================
-- Equality in Wani's forms
-- ============================================
-- Wani proves x = x with forwardEqIntro : Π(A:type)(x:A). x =_A x, and rewrites with
-- eqElim h, which it derives for each h in context (Forward.eqForward2): eqElim h
-- takes, binder by binder of h's type, a pair (new, new = old) for each place in the
-- binder's domain and then the binder's argument, and finally a pair for each place in
-- the body, left to right. A place is a term of an object type (an individual or a
-- function on individuals), as in Forward.forEq.

eqElim, forwardEqIntro :: DTT.Preterm
eqElim = DTT.Con "eqElim"
forwardEqIntro = DTT.Con "forwardEqIntro"

apps :: DTT.Preterm -> [DTT.Preterm] -> DTT.Preterm
apps = foldl DTT.App

reflAt :: DTT.Preterm -> DTT.Preterm -> DTT.Preterm
reflAt ty x = apps forwardEqIntro [ty, x]

-- | A proof of s = t left to Wani's own search (fillEquations), with the context it is
-- needed in: Wani proves equations its own way, and a sym or trans written out by hand
-- gives a deeper tree than the one its search builds.
eqHole :: Env -> DTT.Preterm -> DTT.Preterm -> DTT.Preterm
eqHole env s t = apps eqHoleMarker (DTT.Eq DTT.Entity s t : [maybe unknownType id ty | Binder _ ty <- envBinders env])

eqHoleMarker, unknownType :: DTT.Preterm
eqHoleMarker = DTT.Con "?equation"
unknownType = DTT.Con "?unknown"

-- | Fills each eqHole with the first proof Wani's search finds under the setting.
fillEquations :: QT.ProofSearchSetting -> Elaborated -> IO (Either String Elaborated)
fillEquations setting el = do
  let DTT.ProofSearchQuery sig _ _ = elQuery el
      fill :: DTT.Preterm -> ExceptT String IO DTT.Preterm
      fill m = case spine m of
        (h, goal : ctx) | h == eqHoleMarker -> do
          when (unknownType `elem` ctx) $ throwError "an equation under a binder of unknown type"
          found <- liftIO $ try $ timeout (60 * 1000000) $
            ListT.head (Prove.prove' setting (DTT.ProofSearchQuery sig ctx goal))
          let failed why = "Wani " ++ why ++ " the equation " ++ TL.unpack (IText.toText goal)
          case found of
            Left (_ :: SomeException) -> throwError (failed "fails on")
            Right Nothing -> throwError (failed "times out on")
            Right (Just Nothing) -> throwError (failed "does not prove")
            Right (Just (Just tree)) -> return (DTT.trm (I.node tree))
        _ -> descend fill m
  fmap (\term -> el { elTerm = term }) <$> runExceptT (fill (elTerm el))
  where
    spine (DTT.App f x) = let (h, xs) = spine f in (h, xs ++ [x])
    spine m = (m, [])

-- | Whether each signature type, hypothesis and the goal is a type of its own context,
-- which neither the conversion nor the tree built from the term checks. "ok", or the
-- parts Wani cannot form as ill:/timeout:/error: and where (sig:name, ctx:i, goal).
checkWellFormed :: QT.ProofSearchSetting -> Elaborated -> IO String
checkWellFormed setting el = do
  let DTT.ProofSearchQuery sig ctx goal = elQuery el
      formed s c sort ty = do
        r <- try $ timeout (20 * 1000000) $ do
          ts <- Prove.proveWithTerm setting (DTT.ProofSearchQuery s c sort) ty
          evaluate (length ts)
        return $ case r of
          Left (_ :: SomeException) -> "error"
          Right Nothing -> "timeout"
          Right (Just 0) -> "ill"
          Right (Just _) -> "ok"
  -- A constant's type is a type or, for a predicate or function, a kind.
  sigResults <- forM sig $ \(name, ty) -> do
    asType <- formed [] [] DTT.Type ty
    r <- if asType == "ill" then formed [] [] DTT.Kind ty else return asType
    return ("sig:" ++ TL.unpack name, r)
  -- A hypothesis is a type under the hypotheses before it.
  ctxResults <- forM (zip [0 :: Int ..] ctx) $ \(i, ty) ->
    (,) ("ctx:" ++ show i) <$> formed sig (drop (i + 1) ctx) DTT.Type ty
  goalResult <- formed sig ctx DTT.Type goal
  let failures = [r ++ ":" ++ where' | (where', r) <- sigResults ++ ctxResults ++ [("goal", goalResult)], r /= "ok"]
  return (if null failures then "ok" else foldr1 (\a b -> a ++ "," ++ b) failures)

-- | Applies f to the immediate subterms.
descend :: Monad m => (DTT.Preterm -> m DTT.Preterm) -> DTT.Preterm -> m DTT.Preterm
descend f m = case m of
  DTT.Pi a b -> DTT.Pi <$> f a <*> f b
  DTT.Lam a -> DTT.Lam <$> f a
  DTT.App a b -> DTT.App <$> f a <*> f b
  DTT.Not a -> DTT.Not <$> f a
  DTT.Sigma a b -> DTT.Sigma <$> f a <*> f b
  DTT.Pair a b -> DTT.Pair <$> f a <*> f b
  DTT.Proj s a -> DTT.Proj s <$> f a
  DTT.Disj a b -> DTT.Disj <$> f a <*> f b
  DTT.Iota s a -> DTT.Iota s <$> f a
  DTT.Unpack a b c d -> DTT.Unpack <$> f a <*> f b <*> f c <*> f d
  DTT.Succ a -> DTT.Succ <$> f a
  DTT.Natrec a b c d -> DTT.Natrec <$> f a <*> f b <*> f c <*> f d
  DTT.Eq a b c -> DTT.Eq <$> f a <*> f b <*> f c
  DTT.Refl a b -> DTT.Refl <$> f a <*> f b
  DTT.Idpeel a b c -> DTT.Idpeel <$> f a <*> f b <*> f c
  _ -> return m

-- | Rewrites every s to t in the type of h, given s = t.
rewriteTerm :: Env -> DTT.Preterm -> DTT.Preterm -> SExpr
            -> Either String (DTT.Preterm, Maybe DTT.Preterm)
rewriteTerm env s t h = do
  let (headExpr, args) = case h of
        List (f@(Atom a) : xs) | a `notElem` keywords -> (f, xs)
        _ -> (h, [])
  (hd, hdType) <- elab env headExpr Nothing
  unless (isForwardable hd) $ Left ("rewrite needs a hypothesis or its projection: " ++ show headExpr)
  ty <- maybe (Left ("cannot infer the type of " ++ show headExpr)) Right hdType
  (pieces, body) <- walk [] ty args
  unless (isAtomic body) $ Left ("rewrite target is not atomic: " ++ show h)
  when (containsLam body) $ Left ("rewrite target contains a lam: " ++ show h)
  let rewritten = replace s t body
  when (rewritten == body) $ Left ("nothing to rewrite in " ++ show h)
  Right (apps (DTT.App eqElim hd) pieces, Just rewritten)
  where
    isForwardable (DTT.Var _) = True
    isForwardable (DTT.Proj _ m) = isForwardable m
    isForwardable _ = False
    newEqOld = eqHole env t s
    -- `instantiated` holds the arguments given so far, innermost first, in env's scope;
    -- places are found in the uninstantiated type, as forEq sees it.
    walk instantiated ty [] =
      Right (places instantiated ty ((== s) . close instantiated), close instantiated ty)
    walk instantiated (DTT.Pi a b) (x : xs) = do
      (x', _) <- elab env x (Just (close instantiated a))
      (rest, body) <- walk (x' : instantiated) b xs
      Right (places instantiated a (const False) ++ [x'] ++ rest, body)
    walk _ ty _ = Left ("too many arguments for " ++ TL.unpack (IText.toText ty))
    close instantiated ty = foldl (\body (k, x) -> instantiate body (DTT.shiftIndices x k 0)) ty
                              (zip [length instantiated - 1, length instantiated - 2 ..] instantiated)
    places instantiated term rewriteHere = go term
      where
        lenv = foldl (\en _ -> bind Nothing Nothing en) env instantiated
        go m
          -- Wani infers no type for a lam, so it finds no place in a formula with one
          -- (Forward.searchType).
          | containsLam m = []
          | isObject m && rewriteHere m = [t, newEqOld]
          | DTT.App f x <- m = go f ++ go x
          | DTT.Eq _ l r <- m = go l ++ go r
          | isObject m = let v = close instantiated m in [v, reflAt (objectType v) v]
          | otherwise = []
        isObject m = maybe False isObjectType (typeOfLocal m)
        typeOfLocal m = case m of
          DTT.Var i | i < length instantiated -> typeOf env (instantiated !! i)
          _ -> typeOf lenv m
        objectType v = maybe DTT.Entity id (typeOf env v)

isObjectType :: DTT.Preterm -> Bool
isObjectType DTT.Entity = True
isObjectType (DTT.Pi DTT.Entity b) = isObjectType b
isObjectType _ = False

isAtomic :: DTT.Preterm -> Bool
isAtomic t = case t of
  DTT.Eq {} -> True
  DTT.App f _ -> isAtomic' f
  DTT.Con _ -> True
  DTT.Var _ -> True
  _ -> False
  where
    isAtomic' (DTT.App f _) = isAtomic' f
    isAtomic' (DTT.Con _) = True
    isAtomic' (DTT.Var _) = True
    isAtomic' _ = False

replace :: DTT.Preterm -> DTT.Preterm -> DTT.Preterm -> DTT.Preterm
replace s t m
  | m == s = t
  | otherwise = case m of
      DTT.App f x -> DTT.App (replace s t f) (replace s t x)
      DTT.Eq a l r -> DTT.Eq a (replace s t l) (replace s t r)
      _ -> m

-- ============================================
-- Problems
-- ============================================

elaborateProblem :: LlmProblem -> Either String Elaborated
elaborateProblem p = do
  logic <- case lpLogic p of
    "intuitionistic" -> Right QT.Intuitionistic
    "classical" -> Right QT.Classical
    l -> Left ("unknown logic: " ++ l)
  -- elab looks a name up from the first declaration, Wani from the latest
  let names = map fst (lpSignature p)
  forM_ (zip [0 :: Int ..] names) $ \(i, name) ->
    when (name `elem` take i names) $ Left ("declared twice: " ++ name)
  sig <- forM (lpSignature p) $ \(name, tyStr) -> do
    when (name `elem` keywords) $ Left ("keyword used as a name: " ++ name)
    ty <- parseSExpr tyStr >>= convType (Env [] [])
    unless (signatureType ty) $ Left ("not a constant's type: " ++ name ++ " : " ++ tyStr)
    Right (name, ty)
  let env0 = Env sig []
  (env, ctx) <- foldM (\(en, acc) (name, tyStr) -> do
                         ty <- parseSExpr tyStr >>= convType en
                         proposition (name ++ " : " ++ tyStr) ty
                         Right (bind (Just name) (Just ty) en, ty : acc))
                      (env0, []) (lpContext p)
  goal <- parseSExpr (lpGoal p) >>= convType env
  proposition ("goal " ++ lpGoal p) goal
  termExpr <- parseSExpr (lpTerm p)
  let usesDne = Atom "dne" `elem` atoms termExpr
  when (usesDne /= (logic == QT.Classical)) $ Left "logic does not match the use of dne"
  (term, _) <- elab env termExpr (Just goal)
  Right Elaborated
    { elLogic = logic
    -- lightblue keeps the latest declaration first, as it does for the context
    , elQuery = DTT.ProofSearchQuery (reverse [(TL.pack n, t) | (n, t) <- sig]) ctx goal
    , elTerm = term
    }
  where
    atoms (List xs) = concatMap atoms xs
    atoms a = [a]
    -- A constant would otherwise prove a hypothesis or goal written as one of its types.
    proposition what ty = when (signatureType ty) $ Left ("not a proposition: " ++ what)

-- | Constants only: propositions, individuals, and functions, predicates and higher-order
-- constants over them. No proof can be one, as its type ends in type or entity.
signatureType :: DTT.Preterm -> Bool
signatureType t = case t of
  DTT.Type -> True
  DTT.Entity -> True
  DTT.Pi a b -> signatureType a && signatureType b
  _ -> False

-- ============================================
-- --llm-term-selftest
-- ============================================

-- | Small problems in the prompt's syntax (equality, and disjunction elimination),
-- with Wani's own proof term where the conversion is meant to give the same one.
selfTestCases :: [(LlmProblem, Maybe String)]
selfTestCases =
  [ (problem "subst" [("h", "(P a)"), ("e", "(= a b)")] "(P b)" "(rewrite e h)",
     Just "(((eqElim 1) b) (((((((eqElim forwardEqIntro) entity) b) b) ((forwardEqIntro entity) b)) a) 0))")
  , (problem "sym" [("e", "(= a b)")] "(= b a)" "(sym e)",
     Just "(((((((eqElim forwardEqIntro) entity) b) b) ((forwardEqIntro entity) b)) a) 0)")
  , (problem "trans" [("e1", "(= a b)"), ("e2", "(= b c)")] "(= a c)" "(trans e1 e2)",
     Just "(((((eqElim 0) a) 1) c) ((forwardEqIntro entity) c))")
  , (problem "both-sides" [("h", "(R a a)"), ("e", "(= a b)")] "(R b b)" "(rewrite e h)",
     Just "(((((eqElim 1) b) (((((((eqElim forwardEqIntro) entity) b) b) ((forwardEqIntro entity) b)) a) 0)) b) (((((((eqElim forwardEqIntro) entity) b) b) ((forwardEqIntro entity) b)) a) 0))")
  , (problem "under-forall" [("h", "(forall y entity (R a y))"), ("e", "(= a b)")]
       "(forall z entity (R b z))" "(lam w (rewrite e (h w)))",
     Just "λ.((((((eqElim 2) 0) b) (((((((eqElim forwardEqIntro) entity) b) b) ((forwardEqIntro entity) b)) a) 1)) 0) ((forwardEqIntro entity) 0))")
  , (problem "in-function" [("h", "(P (f a))"), ("e", "(= a b)")] "(P (f b))" "(rewrite e h)",
     Just "(((((eqElim 1) f) ((forwardEqIntro (Π entity)entity) f)) b) (((((((eqElim forwardEqIntro) entity) b) b) ((forwardEqIntro entity) b)) a) 0))")
  , (problem "eq-itself" [("h", "(= a c)"), ("e", "(= a b)")] "(= b c)" "(rewrite e h)",
     Just "(((((eqElim 1) b) (((((((eqElim forwardEqIntro) entity) b) b) ((forwardEqIntro entity) b)) a) 0)) c) ((forwardEqIntro entity) c))")
  , (problem "compound-side" [("h", "(P (f a))"), ("e", "(= (f a) b)")] "(P b)" "(rewrite e h)", Nothing)
  , (problem "applied-hypothesis" [("h", "(forall x entity (-> (Q x) (P (f x))))"), ("hq", "(Q a)"), ("e", "(= (f a) b)")]
       "(P b)" "(rewrite e (h a hq))", Nothing)
  , (problem "imp-const" [("h", "(-> (Q a) (P a))"), ("hq", "(Q a)"), ("e", "(= a b)")]
       "(P b)" "(rewrite e (h hq))", Nothing)
  , (problem "forall-imp" [("h", "(forall x entity (-> (Q x) (P x)))"), ("hq", "(Q a)"), ("e", "(= a b)")]
       "(P b)" "(rewrite e (h a hq))", Nothing)
  , (problem "forall-prop-imp" [("h", "(forall x entity (-> p (P x)))"), ("hp", "p"), ("e", "(= a b)")]
       "(P b)" "(rewrite e (h a hp))", Nothing)
  , (problem "case-context" [("h", "(or (P a) (Q a))"), ("hp", "(-> (P a) p)"), ("hq", "(-> (Q a) p)")]
       "p" "(case h p (lam u (hp u)) (lam v (hq v)))", Nothing)
  , (problem "case-forall" [("h", "(forall x entity (or (P x) (Q x)))"), ("hp", "(forall y entity (-> (P y) p))")
       , ("hq", "(forall z entity (-> (Q z) p))")]
       "p" "(case (h a) p (lam u (hp a u)) (lam v (hq a v)))", Nothing)
  , (problem "case-var-result" []
       "(forall x entity (-> (or (P x) (Q x)) (or (Q x) (P x))))"
       "(lam x (lam h (case h (or (Q x) (P x)) (lam u (inr u)) (lam v (inl v)))))", Nothing)
  , (problem "case-var-disj" []
       "(forall x entity (-> (or (P x) (Q x)) (-> (P x) p) (-> (Q x) p) p))"
       "(lam x (lam h (lam hp (lam hq (case h p (lam u (hp u)) (lam v (hq v)))))))", Nothing)
  -- Higher-order constants, as in JSeM's ＃可能, 成る and ほとんど.
  , (higherOrder "ho-member" [("h", "(can (lam y (R y a)) b)")] "(can (lam y (R y a)) b)" "h", Nothing)
  , (higherOrder "ho-apply" [("h", "(forall x entity (-> (can (lam y (R y x)) x) (Q x)))"), ("hc", "(can (lam y (R y a)) a)")]
       "(Q a)" "(h a hc)", Nothing)
  , (higherOrder "ho-outer-var" [("h", "(forall x entity (can (lam y (R y x)) x))")] "(can (lam y (R y a)) a)" "(h a)", Nothing)
  , (higherOrder "ho-exists" [("h", "(exists x entity (and (P x) (can (lam y (R y x)) x)))")]
       "(exists z entity (can (lam y (R y z)) z))" "(pair (fst h) (snd (snd h)))", Nothing)
  , (higherOrder "ho-prop" [("h", "(nar (P a))"), ("hq", "(-> (nar (P a)) (Q a))")] "(Q a)" "(hq h)", Nothing)
  , (higherOrder "ho-two-lams" [("h", "(most (lam y (R y a)) (lam y (and (P y) (Q y))))")]
       "(most (lam y (R y a)) (lam y (and (P y) (Q y))))" "h", Nothing)
  , (higherOrder "ho-nested" [("h", "(can (lam y (can (lam z (R z y)) y)) a)")] "(can (lam y (can (lam z (R z y)) y)) a)" "h", Nothing)
  , (higherOrder "ho-proj-in-body" [("h", "(exists x entity (P x))"), ("hc", "(can (lam y (R y (fst h))) a)")]
       "(can (lam y (R y (fst h))) a)" "hc", Nothing)
  , (higherOrder "ho-eta" [("h", "(can (lam y (P y)) a)")] "(can P a)" "h", Nothing)
  , (higherOrder "ho-premise-rewrite" [("h", "(-> (can (lam y (R y c)) a) (Q a))"), ("e", "(= a b)")]
       "(-> (can (lam y (R y c)) a) (Q b))" "(lam u (rewrite e (h u)))", Nothing)
  -- Each of these should fail to convert.
  , (higherOrder "ho-rewrite-lam" [("h", "(can (lam y (R y c)) a)"), ("e", "(= a b)")]
       "(can (lam y (R y c)) b)" "(rewrite e h)", Nothing)
  , (higherOrder "ho-lam-not-predicate" [("h", "(P (lam y (R y a)))")] "(P (lam y (R y a)))" "h", Nothing)
  , (higherOrder "ho-quantify-predicate" [] "(forall q (-> entity type) (-> (q a) (q a)))" "(lam q (lam h h))", Nothing)
  , (higherOrder "ho-goal-not-proposition" [] "type" "p", Nothing)
  , (LlmProblem "ho-proof-in-signature" "" "intuitionistic" [("k", "false")] [] "false" "k", Nothing)
  , (LlmProblem "declared-twice" "" "intuitionistic" [("a", "entity"), ("P", "(-> entity type)"), ("a", "type")]
       [("h", "(P a)")] "(P a)" "h", Nothing)
  ]
  where
    problem name ctx goal term = LlmProblem name "" "intuitionistic" baseSignature ctx goal term
    higherOrder name ctx goal term = LlmProblem name "" "intuitionistic"
      (baseSignature ++ [ ("can", "(-> (-> entity type) entity type)"), ("nar", "(-> type type)")
                        , ("most", "(-> (-> entity type) (-> entity type) type)") ])
      ctx goal term
    baseSignature =
      [ ("p", "type"), ("a", "entity"), ("b", "entity"), ("c", "entity"), ("P", "(-> entity type)")
      , ("Q", "(-> entity type)"), ("R", "(-> entity entity type)"), ("f", "(-> entity entity)") ]

llmTermSelfTest :: IO ()
llmTermSelfTest = forM_ selfTestCases $ \(p, expected) -> do
  putStrLn $ "== " ++ lpName p
  let settingFor el = QT.defaultProofSearchSetting
        { QT.maxDepth = Just 15, QT.maxTime = Just 30000, QT.logicSystem = Just (elLogic el) }
  converted <- either (return . Left) (\el -> fillEquations (settingFor el) { QT.maxDepth = Just 9 } el)
                 (elaborateProblem p)
  case converted of
    Left err -> putStrLn $ "  conversion failed: " ++ err
    Right el -> do
      let termText = TL.unpack (IText.toText (elTerm el))
      putStrLn $ "  term: " ++ termText
      forM_ expected $ \w -> putStrLn $ "  same as Wani's: " ++ show (termText == w)
      let setting = settingFor el
      built <- try $ timeout (60 * 1000000) $ do
        ts <- Prove.proveWithTerm setting (elQuery el) (elTerm el)
        evaluate (length ts)
      putStrLn $ "  with term: " ++ case built of
        Left (ex :: SomeException) -> "error: " ++ takeWhile (/= '\n') (show ex)
        Right Nothing -> "timeout"
        Right (Just n) -> show n ++ " tree(s)"
      -- Where no term of Wani's is written down yet, show the one it finds.
      when (expected == Nothing) $ do
        found <- try $ timeout (60 * 1000000) $
          ListT.head (Prove.prove' setting { QT.maxDepth = Just 9 } (elQuery el))
        putStrLn $ "  wani's: " ++ case found of
          Left (ex :: SomeException) -> "error: " ++ takeWhile (/= '\n') (show ex)
          Right Nothing -> "timeout"
          Right (Just Nothing) -> "not proved"
          Right (Just (Just tree)) -> TL.unpack (IText.toText (DTT.trm (I.node tree)))
