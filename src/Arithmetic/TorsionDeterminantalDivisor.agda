{-# OPTIONS --safe --without-K #-}
-- The torsion of coker A is counted by the r×r minors of A, r = rank A.
--
-- Let A be an m×n integer matrix of rank r over ℚ, with Smith invariant factors d₁ ∣ … ∣ d_r. Then
--
--     |Tor(coker A)| = d₁⋯d_r = gcd of all r×r minors of A.
--
-- A may be rectangular and need not have full rank. The size r matters: larger minors are all 0, and the gcd of
-- smaller minors is only d₁⋯d_k. For r = 0 the only minor is the empty determinant 1, and the torsion is trivial.
--
--   `minors-gcd`           gcd of |det| over all choices of k rows and k columns;
--   `factor-product`       the product of the invariant factors is the number of classes `index`;
--   `determinantal`        d₁⋯d_r = minors-gcd A r;
--   `torsion-determinantal` the three equal numbers for a Smith form;
--   `count-by-minors`      the statement without a Smith form: any rank r and any torsion count h have h = minors-gcd A r.
--
-- Rows and columns are chosen by arbitrary functions Fin k → Fin m, Fin k → Fin n. A repeated index gives the minor 0
-- and a reordering changes only the sign, so the gcd is the one over increasing choices.
--
-- References.
--   R. P. Stanley, Smith normal form in combinatorics, Theorem 2.4 (d₁⋯d_k is the gcd of the k×k minors),
--     https://arxiv.org/abs/1602.00166
--   W. Stein, Algebraic Number Theory, a Computational Approach, Theorem 2.1.2 and Proposition 2.1.5,
--     https://wstein.org/books/ant/ant.pdf
--   M. Newman, Integral Matrices, Academic Press, 1972, Theorem II.9 (existence and uniqueness of the Smith form).
-- Related Lean theorem for the first equality: `Module.Basis.SmithNormalForm.natCard_torsion_quotient`,
--   https://github.com/TauCetiProject/TauCeti/blob/889d196cf3a0de6adc10f4af973ade7627be7052/TauCeti/LinearAlgebra/FreeModule/Smith/Subquotient.lean
module Arithmetic.TorsionDeterminantalDivisor where

open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd-greatest)
open import Data.Nat.ListAction using (product)
import Data.Nat.Divisibility as ND
open import Data.Fin.Base using (Fin; zero; suc; funToFin; finToFun)
open import Data.Fin.Properties using (finToFun-funToFin)
open import Data.Integer.Base using (+_; ∣_∣)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (∣⇒∣ᵤ; ∣ᵤ⇒∣)
open import Data.List.Base using (map; length)
open import Data.Product.Base using (∃; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; smith)
open import Arithmetic.Saturation using (pivots)
open import Arithmetic.MatrixIndex using (index)
open import Arithmetic.SmithType using (factors)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank; smith-rank) renaming (unique to rank-unique)
open import Arithmetic.TorsionSubgroup using (TorsionCount; smith-torsion)
open import Group.ExactIndex using (order-unique)

private
  variable m n : ℕ

------------------------------------------------------------------------
-- The gcd of a finite family

family-gcd : ∀ {k} → (Fin k → ℕ) → ℕ
family-gcd {zero} f = 0
family-gcd {suc k} f = gcd (f zero) (family-gcd (λ i → f (suc i)))

family-gcd-divides : ∀ {k} (f : Fin k → ℕ) i → family-gcd f ND.∣ f i
family-gcd-divides f zero = gcd[m,n]∣m (f zero) _
family-gcd-divides f (suc i) = ND.∣-trans (gcd[m,n]∣n (f zero) _) (family-gcd-divides (λ i → f (suc i)) i)

family-gcd-greatest : ∀ {k} (f : Fin k → ℕ) {d} → (∀ i → d ND.∣ f i) → d ND.∣ family-gcd f
family-gcd-greatest {zero} f {d} h = d ND.∣0
family-gcd-greatest {suc k} f h = gcd-greatest (h zero) (family-gcd-greatest (λ i → f (suc i)) (λ i → h (suc i)))

------------------------------------------------------------------------
-- The gcd of the k×k minors

minor : ∀ {k} → Matrix m n → (Fin k → Fin m) → (Fin k → Fin n) → Matrix k k
minor A i j a b = A (i a) (j b)

-- The functions Fin k → Fin m, listed by Fin (m ^ k).
choice : ∀ m k → Fin (m N.^ k) → Fin k → Fin m
choice m k = finToFun {m} {k}

minors-gcd : Matrix m n → ℕ → ℕ
minors-gcd {m} {n} A k = family-gcd {m N.^ k} λ i → family-gcd {n N.^ k} λ j →
  ∣ det (minor A (choice m k i) (choice n k j)) ∣

minors-gcd-divides : (A : Matrix m n) (k : ℕ) (i : Fin k → Fin m) (j : Fin k → Fin n) →
  minors-gcd A k ND.∣ ∣ det (minor A i j) ∣
minors-gcd-divides {m} {n} A k i j = subst (minors-gcd A k ND.∣_) (cong ∣_∣ same)
  (ND.∣-trans (family-gcd-divides row (funToFin i)) (family-gcd-divides (entry (funToFin i)) (funToFin j)))
  where
  entry : Fin (m N.^ k) → Fin (n N.^ k) → ℕ
  entry i j = ∣ det (minor A (choice m k i) (choice n k j)) ∣
  row : Fin (m N.^ k) → ℕ
  row i = family-gcd (entry i)
  same : det (minor A (choice m k (funToFin i)) (choice n k (funToFin j))) ≡ det (minor A i j)
  same = det-cong (λ a b → cong₂ A (finToFun-funToFin i a) (finToFun-funToFin j b))

minors-gcd-greatest : (A : Matrix m n) (k : ℕ) {d : ℕ} →
  (∀ (i : Fin k → Fin m) (j : Fin k → Fin n) → d ND.∣ ∣ det (minor A i j) ∣) → d ND.∣ minors-gcd A k
minors-gcd-greatest {m} {n} A k h = family-gcd-greatest {m N.^ k} _ λ i →
  family-gcd-greatest {n N.^ k} _ λ j → h (choice m k i) (choice n k j)

------------------------------------------------------------------------
-- The invariant factors

factor-product : {D : Matrix m n} (s : Smith D) → product (map ∣_∣ (factors s)) ≡ index s
factor-product (no-rows _) = refl
factor-product (no-cols _) = refl
factor-product (zeros _ _) = refl
factor-product (pivot d _ _ _ s) = cong (suc d N.*_) (factor-product s)

factor-count : {D : Matrix m n} (s : Smith D) → length (factors s) ≡ pivots s
factor-count (no-rows _) = refl
factor-count (no-cols _) = refl
factor-count (zeros _ _) = refl
factor-count (pivot d _ _ _ s) = cong suc (factor-count s)

-- Both numbers divide each other, by the two halves of `SmithMinor.Certificate`.
index-minors : {A : Matrix m n} (s : Result A) → index (Result.normal s) ≡ minors-gcd A (Certificate.r s)
index-minors {A = A} s = ND.∣-antisym
  (minors-gcd-greatest A (Certificate.r s) (λ i j → ∣⇒∣ᵤ (Certificate.minor s i j)))
  (∣⇒∣ᵤ (Certificate.greatest s (+ minors-gcd A (Certificate.r s))
    (λ i j → ∣ᵤ⇒∣ (minors-gcd-divides A (Certificate.r s) i j))))

invariant-factors : {A : Matrix m n} → Result A → ℕ
invariant-factors s = product (map ∣_∣ (factors (Result.normal s)))

determinantal : {A : Matrix m n} (s : Result A) {r : ℕ} → Rank (λ i j → ι (A i j)) r →
  invariant-factors s ≡ minors-gcd A r
determinantal {A = A} s ρ = trans (factor-product (Result.normal s))
  (trans (index-minors s) (cong (minors-gcd A) (rank-unique (smith-rank s) ρ)))

------------------------------------------------------------------------
-- The theorem

torsion-determinantal : {A : Matrix m n} (s : Result A) {r : ℕ} → Rank (λ i j → ι (A i j)) r →
  length (factors (Result.normal s)) ≡ r
  × TorsionCount A (invariant-factors s)
  × invariant-factors s ≡ minors-gcd A r
torsion-determinantal {A = A} s ρ =
  trans (factor-count (Result.normal s)) (rank-unique (smith-rank s) ρ) ,
  subst (TorsionCount A) (sym (factor-product (Result.normal s))) (smith-torsion s) ,
  determinantal s ρ

count-by-minors : (A : Matrix m n) {r h : ℕ} → Rank (λ i j → ι (A i j)) r → TorsionCount A h → h ≡ minors-gcd A r
count-by-minors A ρ c = trans (order-unique c (smith-torsion (smith A)))
  (trans (sym (factor-product (Result.normal (smith A)))) (determinantal (smith A) ρ))

-- Every integer matrix has a rank, and its torsion is finite, counted by the minors of that size.
torsion-count : (A : Matrix m n) → ∃ λ r → Rank (λ i j → ι (A i j)) r × TorsionCount A (minors-gcd A r)
torsion-count A = Certificate.r s , smith-rank s , subst (TorsionCount A) (index-minors s) (smith-torsion s)
  where s = smith A
