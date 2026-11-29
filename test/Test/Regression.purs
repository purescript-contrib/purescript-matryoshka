-- | Regression tests with assertions, for `paraM`, `annotateTopDown`,
-- | `annotateTopDownM` and `universe`. Each is checked against a
-- | specification that does not depend on the function under test.
module Test.Regression (regressionTests) where

import Prelude

import Control.Comonad.Cofree (Cofree, head, tail)
import Data.Array as Array
import Data.Foldable (class Foldable, foldlDefault, foldrDefault)
import Data.Functor.Mu (Mu)
import Data.Identity (Identity(..))
import Data.List as List
import Data.Newtype (un)
import Data.Traversable (class Traversable, sequenceDefault)
import Data.Tuple (Tuple(..))
import Effect (Effect)
import Effect.Console (log)
import Effect.Exception (throw)
import Matryoshka (Algebra, GAlgebra, annotateTopDown, annotateTopDownM, cata, embed, para, paraM, universe)

-- A list base functor, local to the tests.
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

type IntList = Mu (ListF Int)

fromArray :: Array Int -> IntList
fromArray = Array.foldr (\x rest -> embed (Cons x rest)) (embed Nil)

-- | The number of elements of a list, by `cata`.
size :: IntList -> Int
size = cata count
  where
  count :: Algebra (ListF Int) Int
  count = case _ of
    Nil -> 0
    Cons _ n -> n + 1

-- | For each element, the size of the list after it. This uses the
-- | subterm that `para` pairs with each recursive result, so it tells
-- | the subterm apart from its parent: [1,2,3] gives [2,1,0].
sizesAfter :: GAlgebra (Tuple IntList) (ListF Int) (Array Int)
sizesAfter = case _ of
  Nil -> []
  Cons _ (Tuple rest sizes) -> Array.cons (size rest) sizes

-- | Depths read off a Cofree annotation of a list, root first.
annotations :: forall a. Cofree (ListF Int) a -> Array a
annotations c = Array.cons (head c) case tail c of
  Nil -> []
  Cons _ rest -> annotations rest

assertEqual :: forall a. Eq a => Show a => String -> a -> a -> Effect Unit
assertEqual label expected actual =
  if expected == actual then log ("pass: " <> label)
  else throw (label <> ": expected " <> show expected <> ", got " <> show actual)

regressionTests :: Effect Unit
regressionTests = do
  let list = fromArray [ 1, 2, 3 ]

  -- para is the reference; paraM in Identity must agree with it.
  assertEqual "para pairs each result with its own subterm"
    [ 2, 1, 0 ]
    (para sizesAfter list)
  assertEqual "paraM in Identity agrees with para"
    (para sizesAfter list)
    (un Identity (paraM (Identity <<< sizesAfter) list))

  -- Top-down depth: the root gets f z, each child f (its parent's annotation).
  let depth d _ = d + 1
  assertEqual "annotateTopDown passes the annotation down"
    [ 1, 2, 3, 4 ]
    (annotations (annotateTopDown depth 0 list))
  assertEqual "annotateTopDownM in Identity agrees with the specification"
    [ 1, 2, 3, 4 ]
    (annotations (un Identity (annotateTopDownM (\d ft -> Identity (depth d ft)) 0 list)))

  -- universe: every subterm, the term itself first. [1,2,3] has 4 nodes.
  assertEqual "universe lists every subterm, starting with the term"
    [ 3, 2, 1, 0 ]
    (Array.fromFoldable (map size (universe list)))
  assertEqual "universe of a leaf is the leaf"
    (List.singleton 0)
    (map size (universe (fromArray [])))
