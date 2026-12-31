{-# OPTIONS --safe --without-K #-}
-- Runs of `Matrix.LDLDecision.decide`, and one use of
-- `Matrix.DiagonalForm.one-positive-reverse`.
module Matrix.LDLDecisionExample where

open import Data.Rational.Base
open import Data.Integer.Base using (+_; -[1+_]; -≤+)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Vec.Functional using (_∷_; []; toList)
open import Data.List.Base using (List)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Matrix.DiagonalForm
open import Matrix.LDLDecision

private
  2ℚ 3ℚ 4ℚ : ℚ
  2ℚ = + 2 / 1
  3ℚ = + 3 / 1
  4ℚ = + 4 / 1

-- The weights of a factorisation, or the negative vector with its value.
data Summary : Set where
  weights : List ℚ → Summary
  witness : List ℚ → ℚ → Summary

summary : ∀ {n} {G : Mat n} → Decision G → Summary
summary (inj₁ F) = weights (toList (Factorization.d F))
summary {G = G} (inj₂ N) = witness (toList v) (form G v)
  where v = NegativeVector.vector N

A B C : Mat 2
A = (1ℚ ∷ 2ℚ ∷ []) ∷ (2ℚ ∷ 4ℚ ∷ []) ∷ []
B = (0ℚ ∷ 1ℚ ∷ []) ∷ (1ℚ ∷ 0ℚ ∷ []) ∷ []
C = (2ℚ ∷ 3ℚ ∷ []) ∷ (3ℚ ∷ 4ℚ ∷ []) ∷ []

D : Mat 3
D = (1ℚ ∷ 0ℚ ∷ 0ℚ ∷ []) ∷ (0ℚ ∷ - 1ℚ ∷ 0ℚ ∷ []) ∷ (0ℚ ∷ 0ℚ ∷ 0ℚ ∷ []) ∷ []

A-sym : Symmetric A
A-sym fzero fzero = refl
A-sym fzero (fsuc fzero) = refl
A-sym (fsuc fzero) fzero = refl
A-sym (fsuc fzero) (fsuc fzero) = refl

B-sym : Symmetric B
B-sym fzero fzero = refl
B-sym fzero (fsuc fzero) = refl
B-sym (fsuc fzero) fzero = refl
B-sym (fsuc fzero) (fsuc fzero) = refl

C-sym : Symmetric C
C-sym fzero fzero = refl
C-sym fzero (fsuc fzero) = refl
C-sym (fsuc fzero) fzero = refl
C-sym (fsuc fzero) (fsuc fzero) = refl

D-sym : Symmetric D
D-sym fzero fzero = refl
D-sym fzero (fsuc fzero) = refl
D-sym fzero (fsuc (fsuc fzero)) = refl
D-sym (fsuc fzero) fzero = refl
D-sym (fsuc fzero) (fsuc fzero) = refl
D-sym (fsuc fzero) (fsuc (fsuc fzero)) = refl
D-sym (fsuc (fsuc fzero)) fzero = refl
D-sym (fsuc (fsuc fzero)) (fsuc fzero) = refl
D-sym (fsuc (fsuc fzero)) (fsuc (fsuc fzero)) = refl

-- [[1,2],[2,4]] is positive semidefinite of rank one.
_ : summary (decide A A-sym) ≡ weights (toList (1ℚ ∷ 0ℚ ∷ []))
_ = refl

-- [[0,1],[1,0]]: zero pivot with a nonzero entry; x = (1, −1), xᵀBx = −2.
_ : summary (decide B B-sym) ≡ witness (toList (1ℚ ∷ - 1ℚ ∷ [])) (- 2ℚ)
_ = refl

-- [[2,3],[3,4]]: the Schur complement is −1/2; x = (−3/2, 1).
_ : summary (decide C C-sym) ≡ witness (toList (-[1+ 2 ] / 2 ∷ 1ℚ ∷ [])) (-[1+ 0 ] / 2)
_ = refl

-- diag(1,−1,0).
_ : summary (decide D D-sym) ≡ witness (toList (0ℚ ∷ 1ℚ ∷ 0ℚ ∷ [])) (- 1ℚ)
_ = refl

-- diag(1,−1) = I·diag(1,−1)·Iᵀ has one positive weight, hence
-- (xᵀHx)(yᵀHy) ≤ (xᵀHy)² whenever xᵀHx > 0.
H L : Mat 2
H = (1ℚ ∷ 0ℚ ∷ []) ∷ (0ℚ ∷ - 1ℚ ∷ []) ∷ []
L = (1ℚ ∷ 0ℚ ∷ []) ∷ (0ℚ ∷ 1ℚ ∷ []) ∷ []

H-factors : Factors H L (1ℚ ∷ - 1ℚ ∷ [])
H-factors fzero fzero = refl
H-factors fzero (fsuc fzero) = refl
H-factors (fsuc fzero) fzero = refl
H-factors (fsuc fzero) (fsuc fzero) = refl

H-reverse : ∀ x y → 0ℚ < form H x → form H x * form H y ≤ bil H x y * bil H x y
H-reverse = one-positive-reverse {L = L} {1ℚ ∷ - 1ℚ ∷ []} H-factors fzero rest
  where
  rest : ∀ j → j ≢ fzero → (1ℚ ∷ - 1ℚ ∷ []) j ≤ 0ℚ
  rest fzero ne = ⊥-elim (ne refl)
  rest (fsuc fzero) _ = *≤* -≤+
