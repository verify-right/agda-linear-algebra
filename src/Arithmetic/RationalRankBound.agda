{-# OPTIONS --safe --without-K #-}
-- A factorization through ℚ^s bounds every nonzero minor by size s, and with
-- `Arithmetic.RationalRankFactor.factor` characterizes rank.
--
-- If A = C · D with C : m × s and D : s × n, then every k × k minor of A with
-- k > s vanishes (`minor-bound`). This is the Cauchy–Binet formula
-- `Matrix.Compound.minor-wide`: a k × k minor of C · D is a sum over
-- k-element subsets of Fin s, and there are none when k > s. Consequently
--
--   * Rank A r and A = C · D give r ≤ s              (`rank-bound`);
--   * A = C · D and a nonzero s × s minor give Rank A s   (`rank-of-factor`).
--
-- With `factor` this says: the rank of A over ℚ is the least s through which A
-- factors, and the factorization of size r exists (`rank-least-factor`).
module Arithmetic.RationalRankBound where

open import Data.Nat.Base using (ℕ; _≤_; _<_)
open import Data.Nat.Properties using (≮⇒≥)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (tabulate; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Product.Base using (∃; _,_; _×_)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; cong₂)
open import Arithmetic.RationalRank using (Rank; rank; module Rank)
open import Arithmetic.RationalRankFactor using (factor)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) using (Matrix; _·_; _≋_)
open import Matrix.Determinant Q.+-*-commutativeRing using (det; det-cong)
open import Matrix.Compound Q.+-*-commutativeRing using (minor; minor-det; minor-wide)

-- A k × k minor of a product through Fin s vanishes when s < k.
product-minor-zero : ∀ {m n s k} (C : Matrix m s) (D : Matrix s n)
  (i : Fin k → Fin m) (j : Fin k → Fin n) → s < k →
  det (λ a b → (C · D) (i a) (j b)) ≡ 0ℚ
product-minor-zero C D i j s<k =
  trans (det-cong (λ a b → cong₂ (C · D) (sym (lookup∘tabulate i a)) (sym (lookup∘tabulate j b))))
    (trans (sym (minor-det (C · D) (tabulate i) (tabulate j))) (minor-wide C D (tabulate i) (tabulate j) s<k))

-- No nonzero k × k minor of A = C · D has k > s.
minor-bound : ∀ {m n s k} {A : Matrix m n} (C : Matrix m s) (D : Matrix s n) → C · D ≋ A →
  (i : Fin k → Fin m) (j : Fin k → Fin n) → det (λ a b → A (i a) (j b)) ≢ 0ℚ → k ≤ s
minor-bound C D e i j nz = ≮⇒≥ λ s<k → nz
  (trans (det-cong (λ a b → sym (e (i a) (j b)))) (product-minor-zero C D i j s<k))

rank-bound : ∀ {m n r s} {A : Matrix m n} → Rank A r → (C : Matrix m s) (D : Matrix s n) →
  C · D ≋ A → r ≤ s
rank-bound rk C D e with Rank.witness rk
... | i , j , nz = minor-bound C D e i j nz

rank-of-factor : ∀ {m n s} {A : Matrix m n} (C : Matrix m s) (D : Matrix s n) → C · D ≋ A →
  (i : Fin s → Fin m) (j : Fin s → Fin n) → det (λ a b → A (i a) (j b)) ≢ 0ℚ → Rank A s
rank-of-factor C D e i j nz = rank (i , j , nz) (λ i′ j′ nz′ → minor-bound C D e i′ j′ nz′)

-- The rank is the least size of a factorization, and it is attained.
rank-least-factor : ∀ {m n r} {A : Matrix m n} → Rank A r →
  (∃ λ (C : Matrix m r) → ∃ λ (D : Matrix r n) → C · D ≋ A) ×
  (∀ {s} (C : Matrix m s) (D : Matrix s n) → C · D ≋ A → r ≤ s)
rank-least-factor rk = factor rk , λ C D e → rank-bound rk C D e
