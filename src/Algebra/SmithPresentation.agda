{-# OPTIONS --safe --without-K #-}
-- Determinantal divisors are invariants of a presentation.
--
-- A matrix A over R presents the module coker A = Rⁿ / (rows of A). Two
-- matrices present the same module when each factors through the other:
-- `Through A B` says B = U·A for some U, so every relation of B is a
-- consequence of the relations of A. Presenting matrices may have different
-- numbers of rows, so they need not be equivalent, and their Smith forms need
-- not have the same shape.
--
-- What is invariant is the sequence of determinantal divisors. From
-- `Algebra.SmithDivisors`, the product of the first k pivots is a greatest
-- common divisor of the k × k minors; here `monotone` shows that factoring
-- through one matrix makes its divisors divide the other's, so two
-- presentations of the same module have associate divisors (`same-prefix`).
--
-- This is the generic counterpart of `Integer.PresentationFactors`, which goes
-- one step further for ℤ: it cancels the products to compare the individual
-- invariant factors. That step needs cancellation in the ring and a canonical
-- choice among associates, neither of which an arbitrary Euclidean domain has.
-- References: S. Lang, Algebra, rev. 3rd ed., Ch. III, §7 (presentations of
--   modules) and Ch. XIII, §4; F. R. Gantmacher, The Theory of Matrices,
--   Vol. 1, Ch. VI, §3.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.SmithPresentation {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; suc; zero; _≤_; s≤s; z≤n)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Matrix.Base semiring using (Matrix; _·_; I; _≋_; ·-assoc; ·-identityʳ)
open import Matrix.Determinant R using (det-cong)
open import Freyd.RelativeImage R using (Through)
import Algebra.EuclideanSmith R E M as S
import Algebra.SmithDivisors R E M as SD
open S using (_∥_; Smith; Result)
open SD using (prefix; factor; Divides; transport; module Divisors)

private
  variable m n p q : ℕ

-- Two elements that divide each other.
Associate : Carrier → Carrier → Set _
Associate a b = (a ∥ b) × (b ∥ a)

private
  -- Past the shape of the matrix the prefix product is 0.
  bound : {A : Matrix m n} (s : Smith A) (k : ℕ) →
    prefix s k ≈ 0# ⊎ (k ≤ m × k ≤ n)
  bound s zero = inj₂ (z≤n , z≤n)
  bound (S.no-rows _) (suc k) = inj₁ (zeroˡ _)
  bound (S.no-cols _) (suc k) = inj₁ (zeroˡ _)
  bound (S.zeros _ _) (suc k) = inj₁ (zeroˡ _)
  bound (S.pivot d B nz e dv s) (suc k) with bound s k
  ... | inj₂ (u , v) = inj₂ (s≤s u , s≤s v)
  ... | inj₁ h = inj₁ (trans (*-congˡ h) (zeroʳ d))

-- `Divisors.greatest` without the hypotheses on k: past the shape of the
-- matrix the prefix product is 0, which everything divides.
greatest : {A : Matrix m n} (r : Result A) (k : ℕ) (d : Carrier) →
  Divides A k d → d ∥ prefix (S.Result.normal r) k
greatest r k d h with bound (S.Result.normal r) k
... | inj₂ (u , v) = Divisors.greatest r u v d h
... | inj₁ e = S.∥-cong (sym e) S.∥-zero

-- If B's relations follow from A's, then A's divisors divide B's.
monotone : {A : Matrix m n} {B : Matrix p n} (r : Result A) (t : Result B) →
  Through A B → ∀ k → prefix (S.Result.normal r) k ∥ prefix (S.Result.normal t) k
monotone {A = A} r t (L , e) k = greatest t k _ λ i j →
  S.∥-cong (det-cong (λ u v → trans (sym (·-assoc L A I (i u) (j v)))
    (trans (·-identityʳ (L · A) (i u) (j v)) (e (i u) (j v)))))
    (transport {A = A} (Divisors.divides r k) (λ u → L (i u)) (λ a v → I a (j v)))

-- Two presentations of the same module have associate determinantal divisors.
same-prefix : {A : Matrix m n} {B : Matrix p n} (r : Result A) (t : Result B) →
  Through A B → Through B A → ∀ k →
  Associate (prefix (S.Result.normal r) k) (prefix (S.Result.normal t) k)
same-prefix r t f g k = monotone r t f k , monotone t r g k
