{-# OPTIONS --safe --without-K #-}
-- The entries of a Smith form: Aᵢⱼ = dᵢ·[i = j], with dᵢ = `factor` (0 past the last pivot).
-- Hence the rows of a Smith form are scaled unit rows, which is the shape that
-- `Algebra.StackedMinorBound.scaled-minor-divides` needs.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.SmithEntries {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does)
open import Matrix.Base semiring using (Matrix)
open import Algebra.SmithShape R using (Smith; no-rows; no-cols; zeros; pivot)
open import Algebra.SmithDivisors R using (factor)

-- Unit matrix of any shape: 1 where the indices agree.
δ : ∀ {m n} → Fin m → Fin n → Carrier
δ i j = if does (toℕ i NP.≟ toℕ j) then 1# else 0#

smith-entry : ∀ {m n} {A : Matrix m n} (s : Smith A) i j → A i j ≈ factor s (toℕ i) * δ i j
smith-entry (no-rows A) () j
smith-entry (no-cols A) i ()
smith-entry (zeros A z) i j = trans (z i j) (sym (zeroˡ _))
smith-entry (pivot d D nz e dv s) Fin.zero Fin.zero = trans (e Fin.zero Fin.zero) (sym (*-identityʳ d))
smith-entry (pivot d D nz e dv s) Fin.zero (Fin.suc j) = trans (e Fin.zero (Fin.suc j)) (sym (zeroʳ d))
smith-entry (pivot d D nz e dv s) (Fin.suc i) Fin.zero = trans (e (Fin.suc i) Fin.zero) (sym (zeroʳ _))
smith-entry (pivot d D nz e dv s) (Fin.suc i) (Fin.suc j) = trans (e (Fin.suc i) (Fin.suc j)) (smith-entry s i j)
