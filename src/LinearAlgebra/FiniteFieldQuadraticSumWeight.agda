{-# OPTIONS --safe --without-K #-}
-- The weight w(π) = χ_F(Res_F(π, f₀)) of `FiniteFieldQuadraticSum.Count` is the weight of
-- `Matrix.QuadraticLSeries` for f₀ monic of odd degree m₀ + 1 = 2j + 1.
--
-- `Matrix.QuadraticLSeries.w π = χ(c^(deg π) · Res(f₀, π))` with c = (−1)^(m₀+1) is defined through the
-- companion matrix of f₀, whereas `FiniteFieldQuadraticSum` uses Res_F(π, f₀) = det f₀(C_π).
-- For π monic irreducible of degree d = e + 1 with d ∣ n,
--   Res(f₀, π) = (−1)^((m₀+1)(e+1)) · Res(π, f₀)          (`FiniteFieldResultantSymmetry.res-symmetry`),
-- so c^(e+1) · Res(f₀, π) = ((−1)^N)² · Res(π, f₀) = Res(π, f₀) with N = (m₀+1)(e+1):
--   * `w-res`: QLS.w π ≡ χ_F(Res_F(π, f₀)).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §8 (resultant).
open import Algebra.Structures using (IsCommutativeRing)
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring
open import Data.Nat.Base as ℕ using (ℕ; suc; _+_; _*_; _^_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (∃; proj₁; proj₂)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
import LinearAlgebra.FiniteFieldTower as FFT
open import LinearAlgebra.FiniteFieldTowerExtension using (module TowerExtension)

module LinearAlgebra.FiniteFieldQuadraticSumWeight {q₀ : ℕ}
  {_⊕_ _⊗_ : Fin (suc q₀) → Fin (suc q₀) → Fin (suc q₀)} {⊖_ : Fin (suc q₀) → Fin (suc q₀)} {𝟘 𝟙 : Fin (suc q₀)}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (g : List (Fin (suc q₀))) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p k r : ℕ) (prime : Prime p) (p≡ : p ≡ suc (k + k)) (card-F : suc q₀ ≡ p ^ r)
  (char-F : TowerExtension.multF isFieldF inverseF 1≢0F g eg J p 𝟙 ≡ 𝟘)
  (m₀ : ℕ) (g₀ : ℕ → Fin (suc q₀)) (j : ℕ) (m₀≡ : m₀ ≡ j + j)
  where

import Algebra.Polynomial.Base isFieldF as PF
import Algebra.Polynomial.MonogenicField isFieldF FinP._≟_ inverseF as MF
import Algebra.Polynomial.MonicFactor isFieldF FinP._≟_ inverseF 1≢0F as MFac
open MFac.Search (λ x → x) (λ x → x) (λ _ → refl) using (monicAt)
open import Algebra.Polynomial.MonicMultiples isFieldF FinP._≟_ inverseF 1≢0F (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (monicAt-of)
import Matrix.Resultant as Resultant
open import Ring.IntegerSolver (record { isCommutativeRing = isFieldF }) using (solve; _:=_; _:*_)
open import Algebra.Polynomial.MonicCount isFieldF FinP._≟_ inverseF using (MonicOf)
import LinearAlgebra.FiniteFieldOddFacts as OF
import LinearAlgebra.FiniteFieldUnitsFin {suc q₀} isFieldF inverseF 1≢0F as UF
import LinearAlgebra.FiniteFieldQuadraticCharacter isFieldF FinP._≟_ inverseF 1≢0F as QF

private
  module Odd = OF.Facts isFieldF inverseF 1≢0F g eg J p k r p≡ card-F char-F
  module AR = Algebra.Properties.Ring (CommutativeRing.ring (record { isCommutativeRing = isFieldF }))
  module FR = CommutativeRing (record { isCommutativeRing = isFieldF })

f₀ : List (Fin (suc q₀))
f₀ = Resultant.monic isFieldF m₀ g₀

open import Algebra.Properties.Semiring.Exp FR.semiring using () renaming (_^_ to _^F_; ^-assocʳ to ^F-assocʳ)

-- c = (−1)^(m₀+1) = (−1)^d a with a = 1.
c : Fin (suc q₀)
c = (⊖ 𝟙) ^F suc m₀

private
  h-data = Odd.half-F
  h = proj₁ h-data
  h>0 = proj₁ (proj₂ h-data)
  odd-F = proj₂ (proj₂ h-data)
  len-F = UF.length-units-odd {h} (cong suc (sym odd-F))

import Matrix.QuadraticLSeries isFieldF FinP._≟_ inverseF 1≢0F {suc q₀} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  {UF.units} UF.unitList h h>0 len-F Odd.neg-F m₀ g₀ c j m₀≡ as QLS
open import Matrix.ResultantWeight isFieldF m₀ g₀ c (QF.χ UF.unitList h h>0 len-F Odd.neg-F)
  (QF.χ-mul UF.unitList h h>0 len-F Odd.neg-F) (QLS.ψ-one) using (pow)

------------------------------------------------------------------------
-- (−1)^(2N) = 1 and c^n = (−1)^((m₀+1) n).

private
  u = ⊖ 𝟙

  involutive = AR.-‿involutive

  u*u : u ⊗ u ≡ 𝟙
  u*u = trans (sym (AR.-‿distribˡ-* 𝟙 u)) (trans (cong ⊖_ (FR.*-identityˡ u)) (involutive 𝟙))

  pow≡^ : ∀ x n → pow x n ≡ x ^F n
  pow≡^ x ℕ.zero = refl
  pow≡^ x (suc n) = cong (x ⊗_) (pow≡^ x n)

  -- ((−1)^N)² = 1.
  sq : ∀ N → (u ^F N) ⊗ (u ^F N) ≡ 𝟙
  sq ℕ.zero = FR.*-identityˡ 𝟙
  sq (suc N) = trans (swap u (u ^F N) u (u ^F N)) (trans (cong₂ _⊗_ u*u (sq N)) (FR.*-identityˡ 𝟙))
    where
    swap : ∀ a b x y → (a ⊗ b) ⊗ (x ⊗ y) ≡ (a ⊗ x) ⊗ (b ⊗ y)
    swap a b x y = solve 4 (λ a b x y → (a :* b) :* (x :* y) := (a :* x) :* (b :* y)) refl a b x y

  -- c^n = (−1)^((m₀+1) n).
  c^ : ∀ n → pow c n ≡ u ^F (suc m₀ * n)
  c^ n = trans (pow≡^ c n) (^F-assocʳ u (suc m₀) n)

------------------------------------------------------------------------
-- The weight of a monic irreducible π of degree e + 1 dividing n.

module _ (e : ℕ) (i : Fin (suc q₀ ^ suc e)) (I : MF.Irreducible (monicAt (suc e) i) e) (d∣n : suc e ∣ suc eg) where
  private
    π = monicAt (suc e) i
    M = monicAt-of (suc e) i

  import LinearAlgebra.FiniteFieldResultantSymmetry isFieldF inverseF 1≢0F g eg J p r prime card-F char-F m₀ g₀ e π I d∣n (MonicOf.top M) as S

  -- QLS.w π = χ(c^(e+1) · Res(f₀, π)) = χ((−1)^N · (−1)^N · Res(π, f₀)) = χ(Res_F(π, f₀)).
  w-res : QLS.w π ≡ QF.χ UF.unitList h h>0 len-F Odd.neg-F (Resultant.res isFieldF e (PF.coeff π) f₀)
  w-res = trans (QLS.w-monic M) (cong (QF.χ UF.unitList h h>0 len-F Odd.neg-F) (trans
    (cong (_⊗ Resultant.res isFieldF m₀ g₀ π) (c^ (suc e)))
    (trans (cong ((u ^F (suc m₀ * suc e)) ⊗_) S.res-symmetry) (trans (sym (FR.*-assoc _ _ _))
    (trans (cong (_⊗ Resultant.res isFieldF e (PF.coeff π) f₀) (sq (suc m₀ * suc e))) (FR.*-identityˡ _))))))
