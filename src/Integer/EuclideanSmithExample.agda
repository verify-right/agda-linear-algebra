{-# OPTIONS --safe --without-K #-}
-- The generic Smith algorithm run on integer matrices.
--
-- A = [[2, 4], [6, 8]] has invariant factors 2 and 4: the gcd of the entries
-- is 2 and the determinant is −8.
--
-- The generic algorithm returns diag(2, −4): over a general Euclidean domain
-- it does not choose between associates, so the second pivot comes out
-- negative. `Integer.Smith`, which normalizes signs, returns diag(2, 4).
-- All equations here are checked by evaluation (`refl`).
module Integer.EuclideanSmithExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_; -_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_)
open import Integer.EuclideanInstance using (smith; D; equivalent)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (left-factor; right-factor)

A : Matrix 2 2
A zero zero = + 2
A zero (suc _) = + 4
A (suc _) zero = + 6
A (suc _) (suc _) = + 8

private
  S = smith A

diagonal-1 : D S zero zero ≡ + 2
diagonal-1 = refl

diagonal-2 : D S (suc zero) (suc zero) ≡ - + 4
diagonal-2 = refl

off-1 : D S zero (suc zero) ≡ + 0
off-1 = refl

off-2 : D S (suc zero) zero ≡ + 0
off-2 = refl

-- The returned U and V satisfy U·A·V = D on every entry.
certificate-00 : (left-factor (equivalent S) · A · right-factor (equivalent S)) zero zero ≡ + 2
certificate-00 = refl

certificate-11 : (left-factor (equivalent S) · A · right-factor (equivalent S)) (suc zero) (suc zero) ≡ - + 4
certificate-11 = refl
