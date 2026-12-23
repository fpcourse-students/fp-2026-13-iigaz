-- | Вывод типов для замкнутых термов по Карри.
module Level1 where

import Control.Monad.Except (MonadError, throwError)
import Control.Monad (foldM)
import Data.Bifunctor (bimap)
import Data.Map qualified as Map
import Data.Set qualified as Set
import Syntax
import Types
import MetaUtils (todo)


-- 1.1. Построение ограничений.
--
-- Допишите ветви Lam, App и If в equations. Последний аргумент —
-- ожидаемый тип терма.

equations :: Env -> Expr -> Ty -> Infer [Equation]
equations env@(Env types) term expected = case term of
  Const _ -> pure [(expected, TInt)]
  BinOp op l r -> do
    left <- equations env l TInt
    right <- equations env r TInt
    let result = if op == Eq then TBool else TInt
    pure ((expected, result) : left ++ right)
  Var name -> case Map.lookup name types of
    Nothing -> throwError ("Свободная переменная: " <> name)
    Just ty -> pure [(expected, ty)]
  Lam var body -> do
    tVar <- fresh
    tBody <- fresh
    bodyEqs <- equations (Env $ Map.insert var tVar types) body tBody
    pure ((expected, tVar :-> tBody) : bodyEqs)
  App l r -> do
    tArg <- fresh
    tReturn <- fresh
    left <- equations env l (tArg :-> tReturn)
    right <- equations env r tArg
    pure ((expected, tReturn) : left ++ right)
  If c t f -> do
    tReturn <- fresh
    cond <- equations env c TBool
    true <- equations env t tReturn
    false <- equations env f tReturn
    pure ((expected, tReturn) : cond ++ true ++ false)


-- 1.2. Главный унификатор.
--
-- Найдите наиболее общий унификатор двух типов. Если его нет,
-- сообщите причину отказа.

unify :: MonadError String m => Ty -> Ty -> m SubstTy
unify (a :-> b) (c :-> d) = do
  subArg <- unify a c
  subRet <- unify (appSubstTy subArg b) (appSubstTy subArg d)
  pure $ subRet <> subArg
unify TInt TInt = pure mempty
unify TBool TBool = pure mempty
unify (TVar a) (TVar b) = pure $
  if a == b then mempty else substTyOf [(a, TVar b)]
unify (TVar a) ty = if Set.member a $ freeTVars ty then
  throwError $ show a ++ " is in free vars of " ++ show ty
  else pure $ substTyOf [(a, ty)]
unify ty (TVar a) = unify (TVar a) ty
unify a b = throwError $ "Could not unify types: " ++ show a ++ " and " ++ show b

-- 1.3. Решение системы уравнений.
--
-- Решите систему, выбирая по одному уравнению и накапливая подстановку.
-- В системе [a ~ b → b, b ~ Int] итоговая подстановка переводит a в Int → Int.
-- В Types даны применение и композиция подстановок.

solve :: MonadError String m => [Equation] -> m SubstTy
solve = foldM solveEq mempty
  where solveEq subs (ty, ty') =
          flip mappend subs <$> unify (appSubstTy subs ty) (appSubstTy subs ty')


-- 1.4. Главный тип замкнутого терма.
--
-- Найдите главный тип замкнутого терма, применив решение системы ограничений
-- к типу корня. Если у терма нет типа, верните ошибку.

inferClosed :: Expr -> Either String Ty
inferClosed term = runInfer do
  tVar <- fresh
  eqs <- equations (envOf []) term tVar
  solution <- solve eqs
  pure $ appSubstTy solution tVar
