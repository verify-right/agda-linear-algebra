{-# OPTIONS --safe --without-K #-}
-- Power sums of a truncated series do not depend on the truncation degree.
--
-- If Lcoeff n = 0 for n > M and Lcoeff 0 = 1, then the list `series (suc M′) Lcoeff` (M ≤ M′) has the same
-- coefficients as `series (suc M) Lcoeff`, so it has the same Newton power sums
-- (`Polynomial.PowerSumRecursion.powerSum-cong`).
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s)
open import Data.Nat.Properties as ℕP using (≤-trans; ≤-refl; n≤1+n)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Polynomial.PowerSumRecursion ℤP.+-*-commutativeRing using (powerSum; powerSum-cong)
open import Polynomial.LogDerivative ℤP.+-*-commutativeRing using (series; coeff-series)
open import Polynomial.ListRing ℤP.+-*-commutativeRing using (coeff; _≈ₚ_; coeffs)

module Matrix.PowerSumTruncation (Lcoeff : ℕ → ℤ) (M : ℕ)
  (vanish : ∀ k → M < k → Lcoeff k ≡ + 0) (L0 : Lcoeff 0 ≡ + 1) where

coeff-series-beyond : ∀ N (f : ℕ → ℤ) n → N ≤ n → coeff (series N f) n ≡ + 0
coeff-series-beyond zero f n le = refl
coeff-series-beyond (suc N) f (suc n) (s≤s le) = coeff-series-beyond N (λ k → f (suc k)) n le

-- Coefficients of a truncation at degree N > M are those of Lcoeff.
coeff-trunc : ∀ N → M < N → ∀ n → coeff (series N Lcoeff) n ≡ Lcoeff n
coeff-trunc N lt n with n ℕP.<? N
... | yes p = coeff-series N Lcoeff n p
... | no ¬p = trans (coeff-series-beyond N Lcoeff n (ℕP.≮⇒≥ ¬p))
                (sym (vanish n (≤-trans lt (ℕP.≮⇒≥ ¬p))))

series-trunc-≈ : ∀ M′ → M ≤ M′ → series (suc M) Lcoeff ≈ₚ series (suc M′) Lcoeff
series-trunc-≈ M′ le = coeffs λ n →
  trans (coeff-trunc (suc M) (s≤s ≤-refl) n) (sym (coeff-trunc (suc M′) (s≤s le) n))

-- Truncation independence of the power sums.
powerSum-truncation : ∀ M′ → M ≤ M′ → ∀ n →
  powerSum (series (suc M′) Lcoeff) n ≡ powerSum (series (suc M) Lcoeff) n
powerSum-truncation M′ le n = sym (powerSum-cong L0 (series-trunc-≈ M′ le) n)
