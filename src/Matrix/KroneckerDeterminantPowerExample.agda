{-# OPTIONS --safe --without-K #-}
-- Executable check of `Matrix.KroneckerDeterminantPower.det-power` for a concrete 2×2 integer
-- matrix A and k = 2, i.e. for the 4×4 matrix A ⊗ A.
module Matrix.KroneckerDeterminantPowerExample where

open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (+_; -[1+_])
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Kronecker Z.+-*-commutativeSemiring using (Matrix; power)
open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Matrix.KroneckerDeterminantPower Z.+-*-commutativeRing using (det-power; exponent)
open import Algebra.Properties.Semiring.Exp (CommutativeRing.semiring Z.+-*-commutativeRing) using (_^_)

-- A = ( 1  2 )
--     ( 0  3 )            det A = 3
A : Matrix 2 2
A zero zero = + 1
A zero (suc zero) = + 2
A (suc zero) zero = + 0
A (suc zero) (suc zero) = + 3

det-A : det A ≡ + 3
det-A = refl

-- exponent 2 2 = 2 * 2^1 = 4, so det-power predicts det (power 2 A) = det A ^ 4 = 81.
exponent-2-2 : exponent 2 2 ≡ 4
exponent-2-2 = refl

det-A⊗A : det (power 2 A) ≡ + 81
det-A⊗A = refl

-- `det-power` as a propositional check at k = 2 (both sides reduce to + 81).
det-power-check : det (power 2 A) ≡ det A ^ exponent 2 2
det-power-check = refl
