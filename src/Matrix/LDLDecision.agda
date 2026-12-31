{-# OPTIONS --safe --without-K #-}
-- Semidefiniteness of a rational symmetric matrix, with evidence.
--   decide        : G = L·diag(d)·Lᵀ with d ≥ 0, or a vector x with xᵀGx < 0
--   psd-factorize : xᵀGx ≥ 0 for all x implies such a factorisation
-- Symmetric elimination on the leading entry a of G, with first row v:
--   a < 0: e₀ is negative;
--   a > 0: recurse on the Schur complement C − v·vᵀ/a;
--   a = 0, v = 0: recurse on C;
--   a = 0, v ≠ 0: a standard basis vector or `radical-test` is negative.
-- The two recursive cases are one (`Pivot`): for v = a·l,
--   xᵀGx = a(x₀ + l·y)² + yᵀ(C − a·l·lᵀ)y,   x = (x₀, y).
-- This is the ℚ instance of `Matrix.OrderedSignedLDLDecision`.
-- The checker of such certificates is `Matrix.LDLCertificate` in agda-math.
-- Reference: G. H. Golub, C. F. Van Loan, Matrix Computations, 4th ed.,
-- Johns Hopkins University Press, 2013, §4.1–4.2 (LDLᵀ, semidefinite case).
module Matrix.LDLDecision where

open import Data.Rational.Base
open import Data.Rational.Properties
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Nullary using (¬_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; map₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Matrix.DiagonalForm
import Matrix.OrderedSignedLDLDecision as Ordered
open import Matrix.OrderedSymmetricFormRational using (ℚ-field)

private
  strict : ∀ {p q} → p < q → ¬ q ≤ p
  strict p<q q≤p = <-irrefl refl (<-≤-trans p<q q≤p)

private
  module D = Ordered ℚ-field
  variable n : ℕ

open D public using (Mat; bil-basis; module Factorization; Factorization)

record NegativeVector (G : Mat n) : Set where
  field
    vector : Fin n → ℚ
    form<0 : form G vector < 0ℚ

Decision : Mat n → Set
Decision G = Factorization G ⊎ NegativeVector G

private
  rational : {G : Mat n} → D.NegativeVector G → NegativeVector G
  rational N = record { vector = vector ; form<0 = ≰⇒> form<0 }
    where open D.NegativeVector N

------------------------------------------------------------------------
-- One elimination step: the first row of G is a·(1, l), with a ≥ 0.

module Pivot (G : Mat (suc n)) (G-sym : Symmetric G) (a : ℚ) (l : Fin n → ℚ)
  (corner : G fzero fzero ≡ a) (row : ∀ k → G fzero (fsuc k) ≡ a * l k) where

  private module P = D.Pivot G G-sym a l corner row
  open P public using (schur; schur-sym; form-split; extend; extend-factors; lift-factorization)

  lift-negative : NegativeVector schur → NegativeVector G
  lift-negative N = rational (P.lift-negative record { vector = vector ; form<0 = strict form<0 })
    where open NegativeVector N

  lift : 0ℚ ≤ a → Decision schur → Decision G
  lift a≥0 (inj₁ F) = inj₁ (lift-factorization a≥0 F)
  lift a≥0 (inj₂ N) = inj₂ (lift-negative N)

------------------------------------------------------------------------

zero-pivot-negative : (G : Mat (suc n)) → Symmetric G → G fzero fzero ≡ 0ℚ →
  (j : Fin (suc n)) → G fzero j ≢ 0ℚ → NegativeVector G
zero-pivot-negative G s a≡0 j b≢0 = rational (D.zero-pivot-negative G s a≡0 j b≢0)

decide : (G : Mat n) → Symmetric G → Decision G
decide G s = map₂ rational (D.decide G s)

psd-factorize : (G : Mat n) → Symmetric G → (∀ x → 0ℚ ≤ form G x) → Factorization G
psd-factorize = D.psd-factorize
