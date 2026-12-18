{-# OPTIONS --safe --without-K #-}
-- Integer Smith normal form with positive pivots, from the generic algorithm.
--
-- `Algebra.EuclideanSmith` cannot choose between associates, so its pivots are
-- only nonzero: on [[2,4],[6,8]] it returns diag(2, −4). Over ℤ the units are
-- ±1, and multiplying a negative pivot by −1 makes it positive. Feeding that
-- choice to `Algebra.EuclideanSmithNormal` recovers the sign convention of
-- `Integer.Smith`.
--
-- This gives the positivity of the pivots. It does not prove that the result
-- agrees entry by entry with `Integer.Smith`, which would need uniqueness of
-- the invariant factors.
module Integer.SmithPositive where

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; -_; _*_; _<_)
import Data.Integer.Properties as ZP
open import Data.Nat.Base using (zero; suc; s≤s; z≤n)
open import Data.Product.Base using (_,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Integer.EuclideanInstance using (euclidean; measure)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Unit)

-- The pivots are strictly positive.
Positive : ℤ → Set
Positive x = + 0 < x

private
  Positive-cong : ∀ {x y} → x ≡ y → Positive y → Positive x
  Positive-cong refl p = p

open import Algebra.EuclideanSmithNormal ZP.+-*-commutativeRing euclidean measure
  Positive Positive-cong public
  using (SmithP; NormalResult; smith-normal; pivot-normal; Normalizer; normalize)

private
  one minus-one : Unit
  one = record { unit = + 1 ; unit⁻¹ = + 1 ; unit-left = refl ; unit-right = refl }
  minus-one = record { unit = - + 1 ; unit⁻¹ = - + 1 ; unit-left = refl ; unit-right = refl }

  -- 1·a = a and (−1)·a = −a, with the sign made positive.
  pos : ∀ a → ¬ (a ≡ + 0) → Unit
  pos (+ zero) ne = ⊥-elim (ne refl)
  pos (+ suc n) _ = one
  pos -[1+ n ] _ = minus-one

  pos-normal : ∀ a (ne : ¬ (a ≡ + 0)) → Positive (Unit.unit (pos a ne) * a)
  pos-normal (+ zero) ne = ⊥-elim (ne refl)
  pos-normal (+ suc n) _ = ℤ.+<+ (s≤s z≤n)
  pos-normal -[1+ n ] _ = ℤ.+<+ (s≤s z≤n)

  pos-≢0 : ∀ a (ne : ¬ (a ≡ + 0)) → ¬ (Unit.unit (pos a ne) * a ≡ + 0)
  pos-≢0 a ne e = ZP.<-irrefl (sym e) (pos-normal a ne)

-- The normalizer: scale by ±1 to make the pivot positive.
positive : Normalizer
positive = record { scale = pos ; normal = pos-normal ; normal-≢0 = pos-≢0 }


------------------------------------------------------------------------
-- The example of `Integer.EuclideanSmithExample`, now with positive pivots.

open import Data.Fin.Base using (Fin) renaming (zero to f0; suc to fsuc)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (left-factor; right-factor)

A : Matrix 2 2
A f0 f0 = + 2
A f0 (fsuc _) = + 4
A (fsuc _) f0 = + 6
A (fsuc _) (fsuc _) = + 8

private
  R = smith-normal positive A
  Dm = NormalResult.D R

-- Both pivots are positive: diag(2, 4), the sign convention of `Integer.Smith`.
-- The generic algorithm alone returns diag(2, −4).
diagonal-1 : Dm f0 f0 ≡ + 2
diagonal-1 = refl

diagonal-2 : Dm (fsuc f0) (fsuc f0) ≡ + 4
diagonal-2 = refl

off-1 : Dm f0 (fsuc f0) ≡ + 0
off-1 = refl

off-2 : Dm (fsuc f0) f0 ≡ + 0
off-2 = refl

-- The certificate U·A·V = D still holds entrywise.
private
  E = NormalResult.equivalent R

certificate-00 : (left-factor E · A · right-factor E) f0 f0 ≡ + 2
certificate-00 = refl

certificate-11 : (left-factor E · A · right-factor E) (fsuc f0) (fsuc f0) ≡ + 4
certificate-11 = refl
