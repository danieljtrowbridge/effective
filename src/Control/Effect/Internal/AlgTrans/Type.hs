{-|
Module      : Control.Effect.Internal.AlgTrans.Type
Description :
License     : BSD-3-Clause
Maintainer  : Nicolas Wu, Zhixuan Yang
Stability   : experimental
-}
{-# LANGUAGE DataKinds #-}
{-# LANGUAGE TypeFamilies #-}

module Control.Effect.Internal.AlgTrans.Type where

import Data.Kind
import Data.List.Kind
import Control.Effect.Internal.Algebra

-- | Transforming effects @oeffs@ into effects @effs@ on a carrier satisfying @cs@.
type AlgTrans
  :: [Effect]                             -- ^ effs  : input effects
  -> [Effect]                             -- ^ oeffs : output effects
  -> [(Type -> Type) -> (Type -> Type)]   -- ^ ts    : carrier transformer
  -> ((Type -> Type) -> Constraint)       -- ^ cs    : carrier constraint
  -> Type
newtype AlgTrans effs oeffs ts cs = AlgTrans {
   getAT :: forall m . cs m => Algebra oeffs m -> Algebra effs (Apply ts m) }

-- | Transforming /code/ of algebras of @oeffs@ into code of algebras of @effs@.
type AlgTransC
  :: [Effect]                             -- ^ effs  : input effects
  -> [Effect]                             -- ^ oeffs : output effects
  -> [(Type -> Type) -> (Type -> Type)]   -- ^ ts    : carrier transformer
  -> ((Type -> Type) -> Constraint)       -- ^ cs    : carrier constraint
  -> Type
newtype AlgTransC effs oeffs ts cs = AlgTransC {
   getATC :: forall m . cs m => AlgebraC oeffs m -> AlgebraC effs (Apply ts m) }
