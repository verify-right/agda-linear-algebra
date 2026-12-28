{-# OPTIONS --safe --without-K #-}
-- Elementary bounds on the determinantal rank over ℚ.
--
--   `rank-nonzero`   a nonzero entry gives rank ≥ 1 (the 1 × 1 minor);
--   `rank-rows`      rank ≤ number of rows (A = I · A factors through Fin m);
--   `rank-cols`      rank ≤ number of columns (A = A · I);
--   `rank-identity`  the n × n identity has rank n.
-- Gantmacher, The Theory of Matrices, Vol. 1, Chapter I, §3.
module Arithmetic.RationalRankEntry where

open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Data.Fin.Base using (Fin; zero)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _*_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (Matrix; _·_; _≋_; I; ·-identityˡ; ·-identityʳ)
open import Matrix.Determinant Q.+-*-commutativeRing using (det; det-cong; det-identity; det-row-scale; ∏)
open import Arithmetic.RationalRank using (Rank; rank; module Rank)
open import Arithmetic.RationalRankBound using (rank-bound; rank-of-factor)

-- The determinant of a 1 × 1 matrix is its entry.
det-one : ∀ (M : Matrix 1 1) → det M ≡ M zero zero
det-one M = trans (det-cong {1} {M} {λ i j → M i zero * I i j} (λ { zero zero → sym (Q.*-identityʳ (M zero zero)) }))
  (trans (det-row-scale {1} (λ i → M i zero) I)
    (trans (cong (∏ {1} (λ i → M i zero) *_) (det-identity 1)) (trans (Q.*-identityʳ _) (Q.*-identityʳ _))))

rank-nonzero : ∀ {m n r} {A : Matrix m n} → Rank A r → ∀ i j → A i j ≢ 0ℚ → 1 ≤ r
rank-nonzero {A = A} rk i j nz = Rank.maximal rk {1} (λ _ → i) (λ _ → j)
  (λ d → nz (trans (sym (det-one (λ _ _ → A i j))) d))

rank-rows : ∀ {m n r} {A : Matrix m n} → Rank A r → r ≤ m
rank-rows {A = A} rk = rank-bound rk I A (·-identityˡ A)

rank-cols : ∀ {m n r} {A : Matrix m n} → Rank A r → r ≤ n
rank-cols {A = A} rk = rank-bound rk A I (·-identityʳ A)

rank-identity : ∀ n → Rank (I {n}) n
rank-identity n = rank-of-factor {A = I {n}} I I (·-identityˡ I) (λ k → k) (λ k → k)
  (λ d → one≢zero (trans (sym (det-identity n)) d))
  where
  one≢zero : 1ℚ ≢ 0ℚ
  one≢zero ()
