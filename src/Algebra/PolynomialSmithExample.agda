{-# OPTIONS --safe --without-K #-}
-- Smith normal form over 𝔽₂[X], from the generic algorithm.
--
-- A = [[X, 1], [X², X]] has determinant X·X − X² = 0 over 𝔽₂, so its rank is
-- one. The entry 1 is a unit, so the first invariant factor is 1 and the
-- Smith form is diag(1, 0).
-- The equations below are checked by evaluating the algorithm (`refl`).
module Algebra.PolynomialSmithExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Algebra.Polynomial.Base isField using (Poly; polyRing; coeff)
open import Algebra.PolynomialEuclidean isField _≟_ inverse nontrivial using (smith; D; ν)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)

-- X, X² and 1 as coefficient lists over 𝔽₂.
X X² one : Poly
X = o ∷ i ∷ []
X² = o ∷ o ∷ i ∷ []
one = i ∷ []

A : Matrix 2 2
A zero zero = X
A zero (suc _) = one
A (suc _) zero = X²
A (suc _) (suc _) = X

private
  S = smith A

-- The first invariant factor is the constant 1: measure 1, constant term 1.
pivot-measure : ν (D S zero zero) ≡ 1
pivot-measure = refl

pivot-constant : coeff (D S zero zero) 0 ≡ i
pivot-constant = refl

-- The second is 0, and the off-diagonal entries vanish.
second-zero : ν (D S (suc zero) (suc zero)) ≡ 0
second-zero = refl

off-01 : coeff (D S zero (suc zero)) 0 ≡ o
off-01 = refl

off-10 : coeff (D S (suc zero) zero) 0 ≡ o
off-10 = refl
