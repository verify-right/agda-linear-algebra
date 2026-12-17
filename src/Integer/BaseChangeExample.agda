{-# OPTIONS --safe --without-K #-}
-- Regression: base change does not preserve intersections.
-- A = ℤ·(1,0) and B = ℤ·(1,2) in ℤ². Over ℤ the stacked matrix [[1,0],[1,2]] has two Smith pivots
-- (Smith form diag(1,2)), so A + B has rank 2 and A ∩ B = 0. Modulo 2 both rows become (1,0),
-- so the reduced lines coincide: rank [a;b] = 1 over 𝔽₂ and the intersection has dimension 1.
module Integer.BaseChangeExample where

open import Data.Integer.Base using (ℤ; +_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Integer.Smith using (smith; D)
open import Freyd.F2 using (F; o; i; isField; inverse)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)

AB : Fin 2 → Fin 2 → ℤ
AB zero zero = + 1
AB zero (suc _) = + 0
AB (suc _) zero = + 1
AB (suc _) (suc _) = + 2

integral-smith : tabulate (λ r → tabulate (λ c → D (smith AB) r c)) ≡ (+ 1 ∷ + 0 ∷ []) ∷ (+ 0 ∷ + 2 ∷ []) ∷ []
integral-smith = refl

AB₂ : Matrix 2 2
AB₂ _ zero = i
AB₂ _ (suc _) = o

reduced-rank : Solve.rank AB₂ ≡ 1
reduced-rank = refl
