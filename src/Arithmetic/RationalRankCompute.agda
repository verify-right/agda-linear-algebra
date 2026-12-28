{-# OPTIONS --safe --without-K #-}
-- A computable determinantal rank over ℚ.
--
-- `rank A : Σ ℕ (Rank A)` returns the largest r ≤ m for which some r × r minor
-- of the m × n matrix A is nonzero, together with the `Rank` certificate of
-- `Arithmetic.RationalRank` (a nonzero r-minor; every nonzero minor has size ≤ r).
-- Search: nonzero ≠ 0 is decidable over ℚ and the index words of a given size
-- form a finite set, so "some k-minor is nonzero" is decidable (`nonzero-minor?`);
-- the largest such k ≤ m is found by descending from m (`search`). Minors of
-- size k > m vanish because A = I·A factors through Fin m
-- (`Matrix.Compound.minor-wide`), so no larger size can occur.
-- This route works at field level and needs no denominator clearing, unlike the
-- Smith route of `Arithmetic.SmithMinor`; the two ranks agree by
-- `Arithmetic.RationalRank.unique` and `smith-rank`.
module Arithmetic.RationalRankCompute where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (_≟_; ≤-pred; ≤-refl; ≤-trans; <⇒≱; ≤∧≢⇒<; n≤1+n; ≤-antisym)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (any?)
open import Data.Vec.Base using (Vec; []; _∷_; tabulate; lookup)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Product.Base using (Σ; _,_; ∃; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Rational.Base using (ℚ; 0ℚ; _*_)
import Data.Rational.Properties as Q
open import Relation.Nullary using (Dec; yes; no; ¬_; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (Matrix; _·_; I; ·-identityˡ)
open import Matrix.Determinant Q.+-*-commutativeRing using (det; det-cong)
import Matrix.Compound Q.+-*-commutativeRing as C
open import Arithmetic.RationalRank using (Rank; rank)
open import Arithmetic.RationalRankMono using (Vanish; bridge; bridge′)

private
  variable m n : ℕ

-- Existence of a word of length k satisfying a decidable predicate is decidable.
word? : ∀ {m} k (P : Vec (Fin m) k → Set) → (∀ T → Dec (P T)) → Dec (∃ P)
word? zero P P? with P? []
... | yes p = yes ([] , p)
... | no ¬p = no λ { ([] , p) → ¬p p }
word? {m} (suc k) P P? with any? {n = m} (λ x → word? k (λ T → P (x ∷ T)) (λ T → P? (x ∷ T)))
... | yes (x , T , p) = yes (x ∷ T , p)
... | no ¬e = no λ { (x ∷ T , p) → ¬e (x , T , p) }

-- Some k × k minor of A is nonzero (at index words).
NonzeroMinor : Matrix m n → ℕ → Set
NonzeroMinor {m} {n} A k = ∃ λ (T : Vec (Fin m) k) → ∃ λ (S : Vec (Fin n) k) →
  det (λ a b → A (lookup T a) (lookup S b)) ≢ 0ℚ

nonzero-minor? : (A : Matrix m n) (k : ℕ) → Dec (NonzeroMinor A k)
nonzero-minor? {m} {n} A k = word? k _ (λ T → word? k _ (λ S → ¬? (det (λ a b → A (lookup T a) (lookup S b)) Q.≟ 0ℚ)))

-- Words and index functions give the same minors.
to-words : ∀ {m n k} (A : Matrix m n) (i : Fin k → Fin m) (j : Fin k → Fin n) →
  det (λ a b → A (i a) (j b)) ≢ 0ℚ → NonzeroMinor A k
to-words A i j nz = tabulate i , tabulate j , λ z →
  nz (trans (bridge′ A i j) (trans (bridge A (tabulate i) (tabulate j)) z))

from-words : ∀ {m n k} {A : Matrix m n} → NonzeroMinor A k →
  ∃ λ (i : Fin k → Fin m) → ∃ λ (j : Fin k → Fin n) → det (λ a b → A (i a) (j b)) ≢ 0ℚ
from-words (T , S , nz) = lookup T , lookup S , nz

-- Minors larger than the number of rows vanish: A = I·A factors through Fin m.
wide-vanish : ∀ {m n k} (A : Matrix m n) → m < k → ¬ NonzeroMinor A k
wide-vanish {m} {n} {k} A m<k nz with from-words {A = A} nz
... | i , j , ne = ne (trans step₁ (trans (bridge′ (I · A) i j) (C.minor-wide I A (tabulate i) (tabulate j) m<k)))
  where
  step₁ : det (λ a b → A (i a) (j b)) ≡ det (λ a b → (I · A) (i a) (j b))
  step₁ = det-cong {k} (λ a b → sym (·-identityˡ A (i a) (j b)))

-- Descending search for the largest size with a nonzero minor.
search : ∀ {m n} (A : Matrix m n) t → Σ ℕ λ r → NonzeroMinor A r × (∀ k → NonzeroMinor A k → k ≤ t → k ≤ r)
search A zero = zero , to-words A (λ ()) (λ ()) (λ ()) , λ { zero _ _ → z≤n ; (suc k) _ () }
search A (suc t) with nonzero-minor? A (suc t)
... | yes nz = suc t , nz , λ _ _ le → le
... | no ¬nz with search A t
...   | r , w , bound = r , w , λ k nzk le → bound k nzk (pred-≤ k le nzk)
  where
  pred-≤ : ∀ k → k ≤ suc t → NonzeroMinor A k → k ≤ t
  pred-≤ k le nzk with k ≟ suc t
  ... | yes refl = ⊥-elim (¬nz nzk)
  ... | no ne = ≤-pred (≤∧≢⇒< le ne)

-- R1: the rank of a rational matrix, with its certificate.
rank-of : ∀ {m n} (A : Matrix m n) → Σ ℕ (Rank A)
rank-of {m} A with search A m
... | r , nz , bound = r , rank (from-words {A = A} nz) maximal
  where
  maximal : ∀ {k} (i : Fin k → Fin _) (j : Fin k → Fin _) →
    det (λ a b → A (i a) (j b)) ≢ 0ℚ → k ≤ r
  maximal {k} i j ne with k Data.Nat.Properties.≤? m
  ... | yes le = bound k (to-words A i j ne) le
  ... | no ¬le = ⊥-elim (wide-vanish A (Data.Nat.Properties.≰⇒> ¬le) (to-words A i j ne))

rank-value : ∀ {m n} → Matrix m n → ℕ
rank-value A = proj₁ (rank-of A)

rank-certificate : ∀ {m n} (A : Matrix m n) → Rank A (rank-value A)
rank-certificate A = proj₂ (rank-of A)
