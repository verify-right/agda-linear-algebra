{-# OPTIONS --safe --without-K #-}
-- Determinantal rank over ℚ, as in Gantmacher, The Theory of Matrices,
-- Vol. 1, Chapter I, §3. Indices need no ordering or distinctness premise.
module Arithmetic.RationalRank where

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Nat.Properties using (≮⇒≥; ≤-antisym)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Integer.Properties as Z
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; trans; sym; cong)
open import Arithmetic.IntegerRational using (ι; injective; isRingHomomorphism)
open import Matrix.Determinant Q.+-*-commutativeRing using (det)
open import Matrix.Determinant.Hom Z.+-*-commutativeRing Q.+-*-commutativeRing
  ι isRingHomomorphism using (det-hom)
open import Integer.Smith using (Result)
open import Arithmetic.SmithMinor using (module Certificate)

record Rank {m n} (A : Fin m → Fin n → ℚ) (r : ℕ) : Set where
  constructor rank
  field
    witness : ∃ λ (i : Fin r → Fin m) → ∃ λ (j : Fin r → Fin n) →
      det (λ a b → A (i a) (j b)) ≢ 0ℚ
    maximal : ∀ {k} (i : Fin k → Fin m) (j : Fin k → Fin n) →
      det (λ a b → A (i a) (j b)) ≢ 0ℚ → k ≤ r

unique : ∀ {m n r s} {A : Fin m → Fin n → ℚ} → Rank A r → Rank A s → r ≡ s
unique (rank (i , j , x) f) (rank (u , v , y) g) = ≤-antisym (g i j x) (f u v y)

smith-rank : ∀ {m n} {A} (s : Result {m} {n} A) →
  Rank (λ i j → ι (A i j)) (Certificate.r s)
smith-rank {A = A} s with Certificate.nonzero s
... | i , j , ne = rank (i , j , λ e → ne (injective {y = + 0}
  (trans (det-hom (λ a b → A (i a) (j b))) e)))
  (λ u v nz → ≮⇒≥ λ lt → nz (trans (sym (det-hom (λ a b → A (u a) (v b))))
    (cong ι (Certificate.larger-zero s lt u v))))
