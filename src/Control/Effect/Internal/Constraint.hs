{-|
Module      : Control.Effect.Internal.Constraint
Description : Constraint synonyms for constructing carrier constraints
License     : BSD-3-Clause
Maintainer  :
Stability   : experimental
-}
{-# LANGUAGE QuantifiedConstraints #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE UndecidableSuperClasses #-}

module Control.Effect.Internal.Constraint where

import Data.Kind
import Data.List.Kind

-- | The always-true constraint.
class    TruthC (m :: Type -> Type) where
instance TruthC m where

-- | A constraint synonym that is frequently used when composing algebra transformers.
class    (cs2 m, cs1 (Apply ts2 m)) => CompC ts2 cs1 cs2 m where
instance (cs2 m, cs1 (Apply ts2 m)) => CompC ts2 cs1 cs2 m where

-- | A synonym for the conjunction of two constraints @cs1@ and @cs2@ on @m@.
class    (cs1 m, cs2 m) => AndC cs1 cs2 m where
instance (cs1 m, cs2 m) => AndC cs1 cs2 m where

-- | A synonym for the implication of two constraints.
class    (forall m. c m => d m) => ImpliesC c d where
instance (forall m. c m => d m) => ImpliesC c d where

-- | Because `Apply` is not injective, we can't use quantified constraints of
-- the form @forall m. cs (Apply ts m)@, but we can instead use
-- @forall m. ApplyC cs ts m@.
class    (cs (Apply ts m)) => ApplyC cs ts m where
instance (cs (Apply ts m)) => ApplyC cs ts m where

-- | `ApplyC` specialised to @Monad@.
type MonadApply = ApplyC Monad

-- | `Apply`ing @ts@ to @m@ satisfying @cs@ preserves @cs@.
class    (forall m. cs m => ApplyC cs ts m) => PreservesC cs ts where
instance (forall m. cs m => ApplyC cs ts m) => PreservesC cs ts where

-- | A constraint synonym that is frequently used when composing handlers.
class    ( ImpliesC (cs1 `AndC` cs2) (ApplyC cs' ts2)
         , ImpliesC cs' cs1
         , ImpliesC cs' cs2
         ) => CompHC cs1 cs2 ts2 cs' where
instance ( ImpliesC (cs1 `AndC` cs2) (ApplyC cs' ts2)
         , ImpliesC cs' cs1
         , ImpliesC cs' cs2
         ) => CompHC cs1 cs2 ts2 cs' where
