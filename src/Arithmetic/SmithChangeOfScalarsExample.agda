{-# OPTIONS --safe --without-K #-}
-- The change of scalars of `Arithmetic.SmithChangeOfScalars` on a 1×1 matrix.
--
-- The zero 1×1 integer matrix is already in Smith form, with the identity as
-- both factors. Transporting that equivalence gives the rational identity as
-- both factors, and one inverse equation holds by `refl`, because
-- ι (+ 1) = 1ℚ and ι (+ 0) = 0ℚ definitionally.
module Arithmetic.SmithChangeOfScalarsExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero)
open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Rational.Base using (ℚ; 1ℚ)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) as MZ
import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) as MQ
import Matrix.Equivalence Q.+-*-commutativeRing as EQ
open import Arithmetic.SmithChangeOfScalars using (ιM; ιM-invertible; ιM-equivalent)
open import Matrix.Equivalence Z.+-*-commutativeRing using (Equivalent; invertible-I)

-- The 1×1 zero matrix, with the trivial factorization I·A·I = A.
A : MZ.Matrix 1 1
A _ _ = + 0

trivial : Equivalent A A
trivial = record
  { left-factor = MZ.I
  ; right-factor = MZ.I
  ; left-invertible = invertible-I
  ; right-invertible = invertible-I
  ; certificate = MZ.≋-trans (MZ.·-identityʳ (MZ.I MZ.· A)) (MZ.·-identityˡ A)
  }

over-ℚ : EQ.Equivalent (ιM A) (ιM A)
over-ℚ = ιM-equivalent trivial

-- The transported factors are the rational identity.
left-is-I : EQ.left-factor over-ℚ zero zero ≡ 1ℚ
left-is-I = refl

-- One inverse equation, at the single entry.
left-inverse : (EQ.inverse (EQ.left-invertible over-ℚ) MQ.· EQ.left-factor over-ℚ) zero zero ≡ MQ.I {1} zero zero
left-inverse = EQ.left (EQ.left-invertible over-ℚ) zero zero

-- Here it also holds by computation.
left-inverse-refl : (EQ.inverse (EQ.left-invertible over-ℚ) MQ.· EQ.left-factor over-ℚ) zero zero ≡ 1ℚ
left-inverse-refl = refl
