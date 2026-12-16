{-# OPTIONS --safe --without-K #-}
-- Regression for the saturation identity: A = diag(2,3), B = [0 5].
-- Smith forms computed by `refl`: A ~ diag(1,6) (index 6), B·A = [0 15] ~ [15 0] (index 15).
-- The original indices multiply to 6·5 = 30 ≠ 15, so composite indices are not products;
-- the kernel correction is 2. Only the Smith diagonals are checked here.
module Integer.SaturationExample where

open import Data.Integer.Base using (ℤ; +_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Integer.Smith using (smith; D)

A : Fin 2 → Fin 2 → ℤ
A zero zero = + 2
A (suc zero) (suc zero) = + 3
A _ _ = + 0

BA : Fin 1 → Fin 2 → ℤ
BA _ zero = + 0
BA _ (suc _) = + 15

smith-A : tabulate (λ r → tabulate (λ c → D (smith A) r c)) ≡ (+ 1 ∷ + 0 ∷ []) ∷ (+ 0 ∷ + 6 ∷ []) ∷ []
smith-A = refl

smith-BA : tabulate (λ c → D (smith BA) zero c) ≡ + 15 ∷ + 0 ∷ []
smith-BA = refl
