{-# OPTIONS --safe --without-K #-}
-- STATUS: the last line (R.norm-res-root as argument) had not finished checking after 1600 s / 7 GB (MEM=16G); res-embed alone checks in 10 s. See SLOWNESS.md.
-- `FiniteFieldQuadraticSum.Conjugates` with its hypotheses discharged:
--   * `norm-res-root`, `res-embed` from `FiniteFieldQuadraticSumRoots`;
--   * `neg-F`, `h`, `H` from `FiniteFieldOddFacts` for a field of odd characteristic p = 2k + 1.
-- The remaining parameter of the sum is the multiplicative weight w (`Count`, `Assembly`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_; _^_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; proj₁; proj₂)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import LinearAlgebra.FiniteFieldTower as FFT
open import LinearAlgebra.FiniteFieldTowerExtension using (module TowerExtension)

module LinearAlgebra.FiniteFieldQuadraticSumClosed {q₀ : ℕ}
  {_⊕_ _⊗_ : Fin (suc q₀) → Fin (suc q₀) → Fin (suc q₀)} {⊖_ : Fin (suc q₀) → Fin (suc q₀)} {𝟘 𝟙 : Fin (suc q₀)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (g : List (Fin (suc q₀))) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p k r : ℕ) (prime : Prime p) (p≡ : p ≡ suc (k + k)) (card-F : suc q₀ ≡ p ^ r)
  (char-F : TowerExtension.multF isFieldF inverseF 1≢0F g eg J p 𝟙 ≡ 𝟘)
  (f : List (Fin (suc q₀)))
  where

import LinearAlgebra.FiniteFieldOddFacts as OF
import LinearAlgebra.FiniteFieldQuadraticSumRoots isFieldF inverseF 1≢0F g eg J p r prime card-F char-F f as R
module Odd = OF.Facts isFieldF inverseF 1≢0F g eg J p k r p≡ card-F char-F

private
  h-data = Odd.half-F
  H-data = Odd.half-K eg

import LinearAlgebra.FiniteFieldQuadraticSum isFieldF inverseF 1≢0F g eg J p r prime card-F char-F f
  (proj₁ h-data) (proj₁ (proj₂ h-data)) (proj₂ (proj₂ h-data)) Odd.neg-F
  (proj₁ H-data) (proj₁ (proj₂ H-data)) (proj₂ (proj₂ H-data)) as QS

open QS public using (χF; χK; ResF; affine-count; affine-count-χ)
import Algebra.Bundles
open import Relation.Binary.PropositionalEquality using (trans; sym; cong)
private module KR = Algebra.Bundles.CommutativeRing (record { isCommutativeRing = QS.TG.isField })
open import Algebra.Properties.CommutativeSemiring.Exp KR.commutativeSemiring using () renaming (_^_ to _^K_)

module Conj = QS.Conjugates R.RK R.norm-res-root R.res-embed
