{-# OPTIONS --safe --without-K #-}
-- Change of scalars for the integer Smith factorization: ℤ ↪ ℚ.
--
-- An integer matrix A has a Smith result (`Integer.Smith.Result`): a matrix D
-- in Smith form and invertible integer matrices U, V with U·A·V = D. Applying
-- the embedding ι : ℤ → ℚ, z ↦ z/1 (`Arithmetic.IntegerRational`) to every
-- entry carries this data to ℚ: ι U and ι V are invertible over ℚ, with the
-- entrywise images of their integer inverses as inverses, and
-- ι U · ι A · ι V = ι D entrywise (`smith-over-ℚ`).
--
-- The argument is homomorphic only. ι preserves 0, 1, + and ·, so the
-- entrywise map commutes with finite sums (`Matrix.Determinant.Hom.sum-hom`),
-- hence with the matrix product (`ιM-·`) and the identity (`ιM-I`), and every
-- equation between products of integer matrices maps to the corresponding
-- rational equation.
--
-- The divisibility chain d₁ ∣ d₂ ∣ ⋯ inside `Integer.Smith.Smith` is not
-- transported: over a field every nonzero invariant factor is a unit, so the
-- chain carries no information there. Only the factorization and the inverse
-- equations are transported.
--
-- The embedding is `Arithmetic.IntegerRational.ι`, already used for
-- determinants in `Arithmetic.RationalRank`.
module Arithmetic.SmithChangeOfScalars where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ)
import Data.Integer.Properties as Z
open import Data.Rational.Base using (ℚ)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; cong)
open import Arithmetic.IntegerRational using (ι; isRingHomomorphism; *-homo)
open import Matrix.Determinant.Hom Z.+-*-commutativeRing Q.+-*-commutativeRing
  ι isRingHomomorphism using (sum-hom)

import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) as MZ
import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) as MQ
import Matrix.Equivalence Z.+-*-commutativeRing as EZ
import Matrix.Equivalence Q.+-*-commutativeRing as EQ
open import Integer.Smith using (Result)

private
  variable
    m n k : ℕ

------------------------------------------------------------------------
-- The entrywise embedding of matrices

ιM : MZ.Matrix m n → MQ.Matrix m n
ιM A i j = ι (A i j)

ιM-cong : {A B : MZ.Matrix m n} → A MZ.≋ B → ιM A MQ.≋ ιM B
ιM-cong e i j = cong ι (e i j)

-- ι commutes with the entry products and with the finite sum defining A·B.
ιM-· : (A : MZ.Matrix m k) (B : MZ.Matrix k n) → ιM (A MZ.· B) MQ.≋ ιM A MQ.· ιM B
ιM-· {k = k} A B i j = trans (sum-hom (λ l → A i l ℤ.* B l j))
  (MQ.sum-cong-≋ {k} (λ l → *-homo (A i l) (B l j)))

-- ι (+ 1) = 1ℚ and ι (+ 0) = 0ℚ hold definitionally, by `isRingHomomorphism`.
ιM-I : ιM (MZ.I {n}) MQ.≋ MQ.I
ιM-I {suc n} zero zero = refl
ιM-I {suc n} zero (suc j) = refl
ιM-I {suc n} (suc i) zero = refl
ιM-I {suc n} (suc i) (suc j) = ιM-I {n} i j

------------------------------------------------------------------------
-- Transport of invertibility and of a certified equivalence

-- If U·W = I and W·U = I over ℤ then the same equations hold for the images.
ιM-invertible : {U : MZ.Matrix n n} → EZ.Invertible U → EQ.Invertible (ιM U)
ιM-invertible {U = U} u = record
  { inverse = ιM W
  ; left = MQ.≋-trans (MQ.≋-sym (ιM-· W U)) (MQ.≋-trans (ιM-cong (EZ.left u)) ιM-I)
  ; right = MQ.≋-trans (MQ.≋-sym (ιM-· U W)) (MQ.≋-trans (ιM-cong (EZ.right u)) ιM-I)
  }
  where W = EZ.inverse u

-- U·A·V = B over ℤ gives ι U · ι A · ι V = ι B over ℚ, with the same factors.
ιM-equivalent : {A B : MZ.Matrix m n} → EZ.Equivalent A B → EQ.Equivalent (ιM A) (ιM B)
ιM-equivalent {A = A} {B} e = record
  { left-factor = ιM L
  ; right-factor = ιM V
  ; left-invertible = ιM-invertible (EZ.left-invertible e)
  ; right-invertible = ιM-invertible (EZ.right-invertible e)
  ; certificate = MQ.≋-trans
      (MQ.≋-sym (MQ.≋-trans (ιM-· (L MZ.· A) V) (MQ.·-cong (ιM-· L A) MQ.≋-refl)))
      (ιM-cong (EZ.certificate e))
  }
  where
  L = EZ.left-factor e
  V = EZ.right-factor e

-- The Smith factorization of an integer matrix, read over ℚ.
smith-over-ℚ : {A : MZ.Matrix m n} (r : Result A) → EQ.Equivalent (ιM A) (ιM (Result.D r))
smith-over-ℚ r = ιM-equivalent (Result.equivalent r)
