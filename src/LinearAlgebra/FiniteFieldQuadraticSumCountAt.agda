{-# OPTIONS --safe --without-K #-}
-- The affine point count of y² = f₀(x) over one extension field K = F[X]/(g) = F_{qⁿ}, n = eg + 1,
-- in terms of `FiniteFieldQuadraticSumSeries.Sdiv`, for f₀ = X^(m₀+1) + Σ_{i ≤ m₀} g₀ i Xⁱ (`Resultant.monic`).
--
-- Setting: F = F_q on Fin (suc q₀), q = p prime odd (q = 2h + 1), m₀ = 2j, c = (−1)^(m₀+1).
--   * `AA`: the number of pairs (x, y) ∈ K² with y² = f₀(x), as the natural number ∑_x #{y ∈ 0 ∷ K*  | y² = f₀ x}.
--   * `count-at`: AA = qⁿ + Sdiv n, from `FiniteFieldQuadraticSum.Count.affine-count≡` with the weight
--     `Matrix.QuadraticLSeries.w`, justified by `FiniteFieldQuadraticSumWeight.w-res`.
-- Hypothesis (`Conj`): the parameters of `FiniteFieldQuadraticSum.Conjugates`: an element RK e i of K for each
-- monic irreducible π, with N(f₀ x) = RK^t at every root x of π and embed (Res_F(π, f₀)) = RK.
-- `FiniteFieldQuadraticSumRoots` proves it.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_; _*_; _^_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (∃; Σ; _×_; proj₁; proj₂)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as ℤP
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; _∷_; map)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
import LinearAlgebra.FiniteFieldTower as FFT
import Matrix.Resultant as Resultant
open import LinearAlgebra.FiniteFieldTowerExtension using (module TowerExtension)

module LinearAlgebra.FiniteFieldQuadraticSumCountAt {q₀ : ℕ}
  {_⊕_ _⊗_ : Fin (suc q₀) → Fin (suc q₀) → Fin (suc q₀)} {⊖_ : Fin (suc q₀) → Fin (suc q₀)} {𝟘 𝟙 : Fin (suc q₀)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (g : List (Fin (suc q₀))) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (prime : Prime (suc q₀))
  (char-F : TowerExtension.multF isFieldF inverseF 1≢0F g eg J (suc q₀) 𝟙 ≡ 𝟘)
  (h : ℕ) (h>0 : 0 ℕ.< h) (odd-F : h + h ≡ q₀) (neg-F : (⊖ 𝟙) ≢ 𝟙)
  (m₀ : ℕ) (g₀ : ℕ → Fin (suc q₀)) (j : ℕ) (m₀≡ : m₀ ≡ j + j)
  (f₀ : List (Fin (suc q₀))) (f₀≡ : f₀ ≡ Resultant.monic isFieldF m₀ g₀)
  where

import Algebra.Polynomial.Base isFieldF as PF
import Algebra.Polynomial.MonogenicField isFieldF FinP._≟_ inverseF as MF
import Algebra.Polynomial.MonicFactor isFieldF FinP._≟_ inverseF 1≢0F as MFac
open MFac.Search (λ x → x) (λ x → x) (λ _ → refl) using (monicAt)
import Algebra.Polynomial.Base (FFT.Tower.isField isFieldF inverseF 1≢0F g eg J) as PK
import Algebra.Properties.Monoid.Sum ℤP.+-0-monoid as MS
import LinearAlgebra.UniqueListCount as LC
import LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J as BC
import LinearAlgebra.FiniteFieldUnitsFin {suc q₀ ^ suc eg} (FFT.Tower.isField isFieldF inverseF 1≢0F g eg J)
  (FFT.Tower.inverse isFieldF inverseF 1≢0F g eg J) (FFT.Tower.nontrivial isFieldF inverseF 1≢0F g eg J) as UK
import LinearAlgebra.FiniteFieldOddFacts as OF
import LinearAlgebra.FiniteFieldMinimalPolynomialPartition isFieldF inverseF 1≢0F g eg J (suc q₀) 1 prime (sym (ℕP.^-identityʳ (suc q₀))) as MP
open import LinearAlgebra.FiniteFieldNormCharacter (FFT.Tower.isField isFieldF inverseF 1≢0F g eg J)
  (FFT.Tower.inverse isFieldF inverseF 1≢0F g eg J) (FFT.Tower.nontrivial isFieldF inverseF 1≢0F g eg J) using (norm)
import Algebra.Bundles
private module KR = Algebra.Bundles.CommutativeRing (record { isCommutativeRing = FFT.Tower.isField isFieldF inverseF 1≢0F g eg J })
open import Algebra.Properties.CommutativeSemiring.Exp KR.commutativeSemiring using () renaming (_^_ to _^K_)
import LinearAlgebra.FiniteFieldQuadraticSumWeight isFieldF inverseF 1≢0F g eg J (suc q₀) 1 prime (sym (ℕP.^-identityʳ (suc q₀)))
  char-F h h>0 odd-F neg-F m₀ g₀ j m₀≡ as W

private
  module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
  module Odd = OF.Facts isFieldF inverseF 1≢0F g eg J (suc q₀) h 1 (cong suc (sym odd-F)) (sym (ℕP.^-identityʳ (suc q₀))) char-F
  H-data = Odd.half-K eg

import LinearAlgebra.FiniteFieldQuadraticSum isFieldF inverseF 1≢0F g eg J (suc q₀) 1 prime (sym (ℕP.^-identityʳ (suc q₀))) char-F f₀
  h h>0 odd-F neg-F (proj₁ H-data) (proj₁ (proj₂ H-data)) (proj₂ (proj₂ H-data)) as QS

import LinearAlgebra.FiniteFieldQuadraticSumSeries isFieldF inverseF 1≢0F h h>0 odd-F neg-F m₀ g₀ j m₀≡ as QLS

------------------------------------------------------------------------
-- The count as a natural number.

Σℕ : ∀ n → (Fin n → ℕ) → ℕ
Σℕ ℕ.zero a = 0
Σℕ (suc n) a = a Fin.zero + Σℕ n (λ x → a (Fin.suc x))
  where import Data.Fin.Base as Fin

cast : ∀ n (a : Fin n → ℕ) → MS.sum (λ x → ℤ.+ a x) ≡ ℤ.+ Σℕ n a
cast ℕ.zero a = refl
cast (suc n) a = cong (λ z → ℤ.+ a Fin.zero ℤ.+ z) (cast n (λ x → a (Fin.suc x)))
  where import Data.Fin.Base as Fin

AA : ℕ
AA = Σℕ (suc q₀ ^ suc eg) (λ x → LC.count (λ y → (y TG.*K y) FinP.≟ PK.eval (BC.mapP f₀) x) (TG.0K ∷ UK.units))

-- The sum of the fibre counts of y ↦ y² over a function u : K → K; AA is S at x ↦ f₀(x).
S : (TG.K → TG.K) → ℤ
S u = MS.sum (λ x → ℤ.+ LC.count (λ y → (y TG.*K y) FinP.≟ u x) (TG.0K ∷ UK.units))

S-cong : ∀ u v → (∀ x → u x ≡ v x) → S u ≡ S v
S-cong u v e = MS.sum-cong-≗ (λ x → cong (λ w → ℤ.+ LC.count (λ y → (y TG.*K y) FinP.≟ w) (TG.0K ∷ UK.units)) (e x))

S≡AA : S (PK.eval (BC.mapP f₀)) ≡ ℤ.+ AA
S≡AA = cast (suc q₀ ^ suc eg) (λ x → LC.count (λ y → (y TG.*K y) FinP.≟ PK.eval (BC.mapP f₀) x) (TG.0K ∷ UK.units))

-- f₀ (x) depends only on the class of f₀ modulo coefficientwise equality, and the map on coefficients is `TG.embed`.
ev-cong : ∀ p → f₀ PF.≈ₚ p → ∀ x → PK.eval (BC.mapP f₀) x ≡ PK.eval (map TG.embed p) x
ev-cong p e x = PK.eval-cong x (BC.map-cong e)

-- AA is the fibre sum for any polynomial p coefficientwise equal to f₀.
evP : List (Fin (suc q₀)) → TG.K → TG.K
evP p x = PK.eval (map TG.embed p) x

AA-via : ∀ p → f₀ PF.≈ₚ p → ℤ.+ AA ≡ S (evP p)
AA-via p e = trans (sym S≡AA) (S-cong _ _ (ev-cong p e))

AA≡ : QS.affine-count ≡ ℤ.+ AA
AA≡ = cast (suc q₀ ^ suc eg) (λ x → LC.count (λ y → (y TG.*K y) FinP.≟ PK.eval (BC.mapP f₀) x) (TG.0K ∷ UK.units))

-- The hypotheses of `QS.Conjugates`.
ResK : Set
ResK = ∀ e i → MF.Irreducible (monicAt (suc e) i) e → TG.K

NormResRoot : ResK → Set
NormResRoot RK = ∀ e i x I → MP.Root e i x → ∀ t → norm q₀ (t * suc e) (PK.eval (BC.mapP f₀) x) ≡ (RK e i I) ^K t

ResEmbed : ResK → Set
ResEmbed RK = ∀ e i I → TG.embed (QS.ResF e i) ≡ RK e i I

Conj : Set
Conj = Σ ResK (λ RK → NormResRoot RK × ResEmbed RK)

private
  -- The weight at f₀ (abstract), from the weight at `Resultant.monic`.
  w-res : ∀ e i → MF.Irreducible (monicAt (suc e) i) e → suc e ∣ suc eg → QLS.w (monicAt (suc e) i) ≡ QS.χF (QS.ResF e i)
  w-res e i I d∣n = trans (W.w-res e i I d∣n) (cong (QS.χF) (cong (Resultant.res isFieldF e (PF.coeff (monicAt (suc e) i))) (sym f₀≡)))

module _ (C : Conj) where
  ct : QS.affine-count ≡ ℤ.+ (suc q₀ ^ suc eg) ℤ.+ QLS.Sdiv (suc eg)
  ct = QS.Count.affine-count≡ QLS.w (proj₁ C) (proj₁ (proj₂ C)) (proj₂ (proj₂ C)) QLS.w-cong QLS.w-one QLS.w-* w-res

  -- #{(x, y) ∈ K² : y² = f₀(x)} = qⁿ + Sdiv n.
  count-at : ℤ.+ AA ≡ ℤ.+ (suc q₀ ^ suc eg) ℤ.+ QLS.Sdiv (suc eg)
  count-at = trans (sym AA≡) ct
