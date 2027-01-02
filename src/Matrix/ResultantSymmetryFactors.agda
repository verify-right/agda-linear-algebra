{-# OPTIONS --safe --without-K #-}
-- Res(f₀, b) = (−1)^(d·n) Res(b, f₀) for a monic b that is a product of n linear factors.
--
-- `Matrix.ResultantRoot.Symmetry.res-symmetry` proves this for the monic polynomial with the
-- prescribed coefficients of a `Split`. Here b is any monic polynomial (m, g′) with
-- b ≈ Π (X − αᵢ), the form produced by Vieta's formulas for the conjugates of a root:
--   * `coeff-monic-below/top/above`: the coefficients of `Resultant.monic m g`;
--   * `monic-≈`: a monic polynomial P of degree m + 1 equals `monic m g` when g agrees with coeff P up to m;
--   * `res-symmetry-factors`: Res(f₀, monic m g′) = (−1)^(d·(m+1)) Res(monic m g′, f₀), d = deg f₀.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter IV, §8 (resultant).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; s≤s)
module Matrix.ResultantSymmetryFactors {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  where

open import Algebra.Polynomial.Base isRing
open import Data.List.Base using (List; []; _∷_)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Ring) using (_^_)
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong)
open import Data.Nat.Properties using (≤-pred; <-cmp)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Matrix.Resultant as Resultant
import Matrix.ResultantBridge as Bridge
open import Matrix.ResultantRoot isRing using (Split; linProd; split-monic; module Symmetry)
open import Matrix.ResultantFactors isRing using (res-coeff-cong)

private
  tail-above : ∀ m (g : ℕ → R) k j i → k < i → coeff (Resultant.tail-poly isRing m g k j) i ≡ 0#
  tail-above m g zero j (suc zero) _ = refl
  tail-above m g zero j (suc (suc i)) _ = refl
  tail-above m g (suc k) j (suc i) (s≤s lt) = tail-above m g k (suc j) i lt

module _ (m : ℕ) (g : ℕ → R) where
  coeff-monic-below : ∀ i → i ≤ m → coeff (Resultant.monic isRing m g) i ≡ g i
  coeff-monic-below i le = trans (Bridge.coeff-tail-below isRing m g (suc m) 0 i (s≤s le)) refl

  coeff-monic-top : coeff (Resultant.monic isRing m g) (suc m) ≡ 1#
  coeff-monic-top = Bridge.coeff-tail-top isRing m g (suc m) 0

  coeff-monic-above : ∀ i → suc m < i → coeff (Resultant.monic isRing m g) i ≡ 0#
  coeff-monic-above = tail-above m g (suc m) 0

-- A monic polynomial of degree m + 1 is `monic m g` for any g agreeing with its coefficients up to m.
monic-≈ : ∀ {P m} {g : ℕ → R} → (∀ i → i ≤ m → g i ≡ coeff P i) → coeff P (suc m) ≡ 1# →
  (∀ k → suc m < k → coeff P k ≡ 0#) → Resultant.monic isRing m g ≈ₚ P
monic-≈ {P} {m} {g} agree top above = coeffs go
  where
  go : ∀ n → coeff (Resultant.monic isRing m g) n ≡ coeff P n
  go n with <-cmp n (suc m)
  ... | tri< lt _ _ = trans (coeff-monic-below m g n (≤-pred lt)) (agree n (≤-pred lt))
  ... | tri≈ _ refl _ = trans (coeff-monic-top m g) (sym top)
  ... | tri> _ _ gt = trans (coeff-monic-above m g n gt) (sym (above n gt))

module Sym (m₀ : ℕ) (g₀ : ℕ → R) where
  open Bridge isRing m₀ g₀ using (res-cong)

  res-symmetry-factors : ∀ {as m g} → Split as m g → ∀ {g′} → Resultant.monic isRing m g′ ≈ₚ linProd as →
    Resultant.res isRing m₀ g₀ (Resultant.monic isRing m g′) ≡
      ((- 1#) ^ (suc m₀ ℕ.* suc m)) * Resultant.res isRing m g′ (Resultant.monic isRing m₀ g₀)
  res-symmetry-factors {as} {m} {g} s {g′} e =
    trans (res-cong e′) (trans (Symmetry.res-symmetry m₀ g₀ s)
      (cong (((- 1#) ^ (suc m₀ ℕ.* suc m)) *_) (sym (res-coeff-cong m agree (Resultant.monic isRing m₀ g₀)))))
    where
    e′ : Resultant.monic isRing m g′ ≈ₚ Resultant.monic isRing m g
    e′ = ≈-trans e (≈-sym (split-monic s))
    agree : ∀ i → i ≤ m → g′ i ≡ g i
    agree i le = trans (sym (coeff-monic-below m g′ i le)) (trans (at e′ i) (coeff-monic-below m g i le))
