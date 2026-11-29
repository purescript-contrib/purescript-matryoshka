{-
Copyright 2016 SlamData, Inc.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-}

module Matryoshka.Unfold where

import Prelude

import Control.Monad.Free (Free, resume)

import Data.Either (Either(..), either)
import Data.Functor.Nu (Nu, observe, unfold)
import Data.Identity (Identity(..))
import Data.Traversable (class Traversable, traverse)

import Matryoshka.Class.Corecursive (class Corecursive, embed)
import Matryoshka.Class.Recursive (class Recursive, project)
import Matryoshka.Coalgebra (Coalgebra, CoalgebraM, ElgotCoalgebra, GCoalgebra, GCoalgebraM)
import Matryoshka.DistributiveLaw (DistributiveLaw, distAna, distFutu)
import Matryoshka.Transform (CoalgebraicGTransform, Transform, TransformM)
import Matryoshka.Util (mapR, traverseR)

-- | Anamorphism: unfold a seed into a structure, one layer at a time.
-- |
-- | This builds the whole structure before returning, so it does not
-- | terminate when the coalgebra never stops, even into `Nu`. For an
-- | infinite or very deep structure, unfold into `Nu` with `anaNu`.
ana :: forall t f a. Corecursive t f => Coalgebra f a -> a -> t
ana f = go
  where
  go a = embed (go <$> f a)

anaM
  :: forall t f m a
   . Corecursive t f
  => Monad m
  => Traversable f
  => CoalgebraM m f a
  -> a
  -> m t
anaM f = go
  where
  go a = f a >>= (map embed <<< traverse go)

gana
  :: forall t f n a
   . Corecursive t f
  => Monad n
  => DistributiveLaw n f
  -> GCoalgebra n f a
  -> a
  -> t
gana k f = go <<< pure <<< f
  where
  go a = embed $ map (go <<< map f <<< join) (k a)

ganaM
  :: forall t f m n a
   . Corecursive t f
  => Monad m
  => Monad n
  => Traversable f
  => Traversable n
  => DistributiveLaw n f
  -> GCoalgebraM n m f a
  -> a
  -> m t
ganaM k f = go <=< map pure <<< f
  where
  go a = embed <$> traverse (go <=< traverse f <<< join) (k a)

elgotAna
  :: forall t f n a
   . Corecursive t f
  => Monad n
  => DistributiveLaw n f
  -> ElgotCoalgebra n f a
  -> a
  -> t
elgotAna k f = go <<< f
  where
  go a = embed $ (go <<< (f =<< _)) <$> k a

transAna
  :: forall t f u g
   . Recursive t f
  => Corecursive u g
  => Transform t f g
  -> t
  -> u
transAna f = go
  where
  go t = mapR (map go <<< f) t

transAnaT :: forall t f. Recursive t f => Corecursive t f => (t -> t) -> t -> t
transAnaT f = go
  where
  go t = mapR (map go) (f t)

transAnaM
  :: forall t f u g m
   . Recursive t f
  => Corecursive u g
  => Monad m
  => Traversable g
  => TransformM m t f g
  -> t
  -> m u
transAnaM f = go
  where
  go t = traverseR (traverse go <=< f) t

transAnaTM
  :: forall t f m
   . Recursive t f
  => Corecursive t f
  => Monad m
  => Traversable f
  => Coalgebra m t
  -> t
  -> m t
transAnaTM f = go
  where
  go t = traverseR (traverse go) =<< f t

-- | Postpromorphism: an unfold that applies a natural transformation to
-- | every layer below the first.
-- |
-- | This builds the whole structure before returning, so it does not
-- | terminate when the coalgebra never stops.
postpro
  :: forall t f a
   . Recursive t f
  => Corecursive t f
  => (f ~> f)
  -> Coalgebra f a
  -> a
  -> t
postpro f g = gpostpro distAna f (map Identity <<< g)

gpostpro
  :: forall t f n a
   . Recursive t f
  => Corecursive t f
  => Monad n
  => DistributiveLaw n f
  -> (f ~> f)
  -> GCoalgebra n f a
  -> a
  -> t
gpostpro f g h = go <<< pure
  where
  go na = embed $ (ana (g <<< project) <<< go <<< join) <$> f (h <$> na)

transPostpro
  :: forall t f u g
   . Recursive t f
  => Recursive u g
  => Corecursive u g
  => (g ~> g)
  -> Transform t f g
  -> t
  -> u
transPostpro f g = go
  where
  go t = mapR (map (transAna f <<< go) <<< g) t

-- | Apomorphism: an unfold that may finish early with a ready-made rest.
-- |
-- | This builds the whole structure before returning, so it does not
-- | terminate when the coalgebra never finishes early, even into `Nu`. (A
-- | ready-made rest is used as it is, so a lazy infinite rest is fine.)
-- | For an infinite or very deep structure, unfold into `Nu` with `apoNu`.
apo :: forall t f a. Corecursive t f => GCoalgebra (Either t) f a -> a -> t
apo f = go
  where
  go a = embed $ either identity go <$> f a

-- | Generalised apomorphism: an unfold that may hand its seed to a helper
-- | coalgebra.
-- |
-- | This builds the whole structure before returning, so it does not
-- | terminate when the coalgebra never stops, even into `Nu`. For an
-- | infinite or very deep structure, unfold into `Nu` with `gapoNu`.
gapo
  :: forall t f a b
   . Corecursive t f
  => Coalgebra f b
  -> GCoalgebra (Either b) f a
  -> a
  -> t
gapo f g = go
  where
  go a = embed $ either anaf go <$> g a
  anaf = ana f

apoM
  :: forall t f m a
   . Corecursive t f
  => Monad m
  => Traversable f
  => GCoalgebraM (Either t) m f a
  -> a
  -> m t
apoM f = go
  where
  go a = embed <$> (traverse (either pure go) =<< f a)

elgotApo :: forall t f a. Corecursive t f => ElgotCoalgebra (Either t) f a -> a -> t
elgotApo f = go
  where
  go a = either identity (embed <<< map go) $ f a

transApo
  :: forall t f u g
   . Recursive t f
  => Corecursive u g
  => CoalgebraicGTransform (Either u) t f g
  -> t
  -> u
transApo f = go
  where
  go t = mapR (map (either identity go) <<< f) t

transApoT
  :: forall t f
   . Recursive t f
  => Corecursive t f
  => (t -> Either t t)
  -> t
  -> t
transApoT f = go
  where
  go t = either identity (mapR (map go)) $ f t

-- | Futumorphism: an unfold that may emit several layers at once.
-- |
-- | This builds the whole structure before returning, so it does not
-- | terminate when the coalgebra never stops, even into `Nu`. For an
-- | infinite or very deep structure, unfold into `Nu` with `futuNu`.
futu :: forall t f a. Corecursive t f => GCoalgebra (Free f) f a -> a -> t
futu = gana distFutu

elgotFutu :: forall t f a. Corecursive t f => ElgotCoalgebra (Free f) f a -> a -> t
elgotFutu = elgotAna distFutu

futuM
  :: forall t f m a
   . Corecursive t f
  => Monad m
  => Traversable f
  => GCoalgebraM (Free f) m f a
  -> a
  -> m t
futuM f = go
  where
  go a = map embed <<< traverse loop =<< f a
  loop x = either (map embed <<< traverse loop) go (resume x)

colambek :: forall t f. Recursive t f => Corecursive t f => f t -> t
colambek = ana (map project)

-- | `ana` into `Nu`, lazily: the seed and the coalgebra are stored, and
-- | each layer is produced only when it is observed. Unlike `ana`, this
-- | terminates when the coalgebra never stops, because `Nu` can hold an
-- | infinite structure that a strict `ana` would try to build in full.
anaNu :: forall f a. Functor f => Coalgebra f a -> a -> Nu f
anaNu f a = unfold a f

-- | `apo` into `Nu`, lazily. See `anaNu`.
apoNu :: forall f a. Functor f => GCoalgebra (Either (Nu f)) f a -> a -> Nu f
apoNu f a = unfold (Right a) step
  where
  step = case _ of
    Left done -> Left <$> observe done
    Right seed -> f seed

-- | `gapo` into `Nu`, lazily. See `anaNu`.
gapoNu
  :: forall f a b
   . Functor f
  => Coalgebra f b
  -> GCoalgebra (Either b) f a
  -> a
  -> Nu f
gapoNu f g a = unfold (Right a) step
  where
  step = case _ of
    Left helper -> Left <$> f helper
    Right seed -> g seed

-- | `futu` into `Nu`, lazily. See `anaNu`.
futuNu :: forall f a. Functor f => GCoalgebra (Free f) f a -> a -> Nu f
futuNu f a = unfold (pure a) step
  where
  step layers = case resume layers of
    Left layer -> layer
    Right seed -> f seed
