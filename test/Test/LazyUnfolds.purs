-- | Tests for the lazy unfolds into `Nu`: each terminates on a coalgebra
-- | that never stops, and on finite seeds each agrees with its eager
-- | counterpart (`ana`, `apo`, `gapo`, `futu`) unfolding into `Mu`.
module Test.LazyUnfolds (lazyUnfoldTests) where

import Prelude

import Control.Monad.Free (Free, wrap)
import Data.Array as Array
import Data.Either (Either(..))
import Data.Foldable (class Foldable, foldlDefault, foldrDefault)
import Data.Functor.Mu (Mu)
import Data.Functor.Nu (Nu, observe)
import Data.Traversable (class Traversable, sequenceDefault)
import Effect (Effect)
import Effect.Console (log)
import Effect.Exception (throw)
import Matryoshka (class Recursive, Algebra, Coalgebra, GCoalgebra, ana, anaNu, apo, apoNu, cata, embed, futu, futuNu, gapo, gapoNu)

data ListF a r = Nil | Cons a r

derive instance Functor (ListF a)

instance Foldable (ListF a) where
  foldMap f = case _ of
    Nil -> mempty
    Cons _ r -> f r
  foldr f = foldrDefault f
  foldl f = foldlDefault f

instance Traversable (ListF a) where
  traverse f = case _ of
    Nil -> pure Nil
    Cons a r -> Cons a <$> f r
  sequence = sequenceDefault

-- | The first `n` elements of a possibly infinite list, observing only
-- | as many layers as it needs.
take :: Int -> Nu (ListF Int) -> Array Int
take n list
  | n <= 0 = []
  | otherwise = case observe list of
      Nil -> []
      Cons x rest -> Array.cons x (take (n - 1) rest)

-- | Every element of a finite list, by `cata`.
toArray :: forall t. Recursive t (ListF Int) => t -> Array Int
toArray = cata collect
  where
  collect :: Algebra (ListF Int) (Array Int)
  collect = case _ of
    Nil -> []
    Cons x rest -> Array.cons x rest

assertEqual :: forall a. Eq a => Show a => String -> a -> a -> Effect Unit
assertEqual label expected actual =
  if expected == actual then log ("pass: " <> label)
  else throw (label <> ": expected " <> show expected <> ", got " <> show actual)

-- Coalgebras that never stop.

naturals :: Coalgebra (ListF Int) Int
naturals n = Cons n (n + 1)

-- | Sevens, for ever.
sevens :: Nu (ListF Int)
sevens = anaNu (\_ -> Cons 7 unit) unit

-- | Emit 0, 1, 2, then finish with a ready-made rest that is itself infinite.
countThenSevens :: GCoalgebra (Either (Nu (ListF Int))) (ListF Int) Int
countThenSevens n
  | n < 2 = Cons n (Right (n + 1))
  | otherwise = Cons n (Left sevens)

-- | Count up, finishing early only at a number that never comes.
neverFinishes :: GCoalgebra (Either (Nu (ListF Int))) (ListF Int) Int
neverFinishes n
  | n < 0 = Cons n (Left sevens)
  | otherwise = Cons n (Right (n + 1))

-- | Climb to 3, then hand the seed to a helper that counts down for ever.
downForEver :: Coalgebra (ListF Int) Int
downForEver n = Cons n (n - 1)

climb :: Int -> GCoalgebra (Either Int) (ListF Int) Int
climb peak n
  | n < peak = Cons n (Right (n + 1))
  | otherwise = Cons n (Left (n - 1))

-- | Emit each number twice per step, for ever.
twice :: GCoalgebra (Free (ListF Int)) (ListF Int) Int
twice n = Cons n (wrap (Cons n (pure (n + 1))))

-- Coalgebras that stop, for agreement with the eager unfolds.

countdown :: Coalgebra (ListF Int) Int
countdown n
  | n <= 0 = Nil
  | otherwise = Cons n (n - 1)

twiceTo :: Int -> GCoalgebra (Free (ListF Int)) (ListF Int) Int
twiceTo limit n
  | n >= limit = Nil
  | otherwise = Cons n (wrap (Cons n (pure (n + 1))))

lazyUnfoldTests :: Effect Unit
lazyUnfoldTests = do
  -- Coalgebras that never stop: the lazy unfolds terminate.
  assertEqual "anaNu unfolds the naturals, observed 5 layers deep"
    [ 0, 1, 2, 3, 4 ]
    (take 5 (anaNu naturals 0))
  assertEqual "apoNu runs for ever when it never finishes early"
    [ 0, 1, 2, 3, 4 ]
    (take 5 (apoNu neverFinishes 0))
  assertEqual "apoNu finishes early with an infinite rest"
    [ 0, 1, 2, 7, 7, 7 ]
    (take 6 (apoNu countThenSevens 0))
  assertEqual "gapoNu hands its seed to a helper that never stops"
    [ 1, 2, 3, 2, 1, 0, -1 ]
    (take 7 (gapoNu downForEver (climb 3) 1))
  assertEqual "futuNu emits two layers per step, for ever"
    [ 0, 0, 1, 1, 2, 2 ]
    (take 6 (futuNu twice 0))

  -- Coalgebras that stop: each lazy unfold agrees with the eager one into Mu.
  assertEqual "anaNu agrees with ana on a finite seed"
    (toArray (ana countdown 4 :: Mu (ListF Int)))
    (toArray (anaNu countdown 4))
  assertEqual "apoNu agrees with apo on a finite seed"
    (toArray (apo (finishWith (embed Nil)) 0 :: Mu (ListF Int)))
    (toArray (apoNu (finishWith (embed Nil)) 0))
  assertEqual "gapoNu agrees with gapo on a finite seed"
    (toArray (gapo countdown (climb 3) 1 :: Mu (ListF Int)))
    (toArray (gapoNu countdown (climb 3) 1))
  assertEqual "futuNu agrees with futu on a finite seed"
    (toArray (futu (twiceTo 3) 0 :: Mu (ListF Int)))
    (toArray (futuNu (twiceTo 3) 0))
  where
  -- Emit 0, 1, 2, then finish with the given rest.
  finishWith :: forall t. t -> GCoalgebra (Either t) (ListF Int) Int
  finishWith rest n
    | n < 2 = Cons n (Right (n + 1))
    | otherwise = Cons n (Left rest)
