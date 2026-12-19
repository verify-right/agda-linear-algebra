{-# OPTIONS --safe --without-K #-}
-- Local exponents of [G ; D] for a diagonal presentation D (upper-bound half).
--
-- Let D = diag d have local exponents e₀ ≤ … ≤ e_{n−1} (π^{eₐ} ∣ dₐ) and let G
-- be a k × n matrix. The first n pivots of a Smith form of the stacked matrix
-- [G ; D] have exponent sum at least e₀ + … + e_{n−k−1}: the product of the first
-- n pivots is a greatest common divisor of the n × n minors
-- (`Algebra.SmithDivisors.Divisors.greatest`), and π^E divides every such minor
-- (`Algebra.StackedMinorBound.minor-divides`).
-- With D presenting M and G generating N, M/N is presented by [G ; D], so
-- len N = len M − len(M/N) ≤ e_{n−k} + … + e_{n−1}, the sum of the k largest exponents.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III, §7 and Ch. XIII, §4.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.SubmoduleLengthUpper {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _≤_; z≤n) renaming (_+_ to _+ℕ_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; toℕ)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Matrix.BlockCat semiring using (vcat)
open import Matrix.QuotientDiagonal R using (diag)
import Algebra.EuclideanSmith R E M as S
open import Algebra.SmithDivisors R using (factor; module Divisors; prefix)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation; divides⇒≤; Dvd; πpow)
open import Algebra.SmithLocalExponents R using (vsum; valuation-product; product-nz)
open import Algebra.StackedMinorBound R using (minor-divides)
open import Fin.ExponentSums using (shift; Sx; shift-sum)
open import Fin.InjectiveSum using (Σ)

stack-exponents-≥ : (U : Uniformizer) {n k : ℕ} (d : Fin n → Carrier) (G : Matrix k n) (e : ℕ → ℕ)
  (mono : ∀ a b → a ≤ b → e a ≤ e b)
  (hd : ∀ a → Dvd (πpow U (e (toℕ a))) (d a))
  (t : S.Result (vcat G (diag d)))
  (nz′ : ∀ i → i < n → ¬ (factor (S.Result.normal t) i ≈ 0#)) →
  Σ n (λ x → shift e k (toℕ x)) ≤ vsum U (factor (S.Result.normal t)) n nz′
stack-exponents-≥ U {n} {k} d G e mono hd t nz′ =
  P.subst (Σ n (λ x → shift e k (toℕ x)) ≤_) (valuation-product U _ n nz′)
    (divides⇒≤ U _ (product-nz U _ n nz′) _
      (Divisors.greatest t (NP.m≤n+m n k) NP.≤-refl _ (minor-divides U d G e mono hd)))

-- With n = m + k: the m smallest exponents sum to at most the exponent sum of [G ; D].
-- Together with S e n = S e m + (the k largest exponents) (`Fin.ExponentSums.Σ-add`), the
-- quotient M/N loses at most the k largest exponents: len N ≤ their sum.
stack-exponents-≥′ : (U : Uniformizer) {m k : ℕ} (d : Fin (m +ℕ k) → Carrier) (G : Matrix k (m +ℕ k)) (e : ℕ → ℕ)
  (mono : ∀ a b → a ≤ b → e a ≤ e b)
  (hd : ∀ a → Dvd (πpow U (e (toℕ a))) (d a))
  (t : S.Result (vcat G (diag d)))
  (nz′ : ∀ i → i < m +ℕ k → ¬ (factor (S.Result.normal t) i ≈ 0#)) →
  Sx e m ≤ vsum U (factor (S.Result.normal t)) (m +ℕ k) nz′
stack-exponents-≥′ U {m} {k} d G e mono hd t nz′ =
  P.subst (_≤ _) (shift-sum e k m (m +ℕ k) P.refl) (stack-exponents-≥ U d G e mono hd t nz′)
