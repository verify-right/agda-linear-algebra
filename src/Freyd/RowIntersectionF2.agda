{-# OPTIONS --safe --without-K #-}

module Freyd.RowIntersectionF2 where

open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import Freyd.FieldKernel isField inverse nontrivial using (fieldWeakKernel)
open import Freyd.RowIntersection Field using (module Pullback)

private
  horizontal diagonal : Fin 1 → Fin 2 → F
  horizontal _ zero = i
  horizontal _ (suc zero) = o
  diagonal _ _ = i

  module Distinct = Pullback fieldWeakKernel horizontal diagonal
  module Equal = Pullback fieldWeakKernel horizontal horizontal

distinct-intersection : Distinct.generators ≡ 0
distinct-intersection = refl

equal-intersection : Equal.generators ≡ 1
equal-intersection = refl

equal-intersection-first-coordinate : Equal.intersection zero zero ≡ i
equal-intersection-first-coordinate = refl

equal-intersection-second-coordinate : Equal.intersection zero (suc zero) ≡ o
equal-intersection-second-coordinate = refl
