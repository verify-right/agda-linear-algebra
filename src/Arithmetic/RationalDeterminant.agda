{-# OPTIONS --safe --without-K #-}

-- A positive integer determinant stays a positive integer over ℚ.
--
-- If G is an integer matrix with det G > 0 and H is a rational matrix with
-- H(i,j) = ι G(i,j), then det H = (n+1)·1 for some n, where ι : ℤ → ℚ is the
-- embedding.  This is `Matrix.Determinant.Hom.det-hom` (the analogue of
-- Mathlib `RingHom.map_det`) followed by ι(n+1) = (n+1)·1.
-- Stated for abstract matrices so that clients need not normalise large Gram matrices.

module Arithmetic.RationalDeterminant where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)
open import Data.Integer.Base as ZB using (ℤ; +_)
import Data.Integer.Properties as Z
open import Data.Rational.Base as ℚ using (ℚ; 1ℚ)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)

open import Algebra.Properties.Semiring.Mult (CommutativeRing.semiring QP.+-*-commutativeRing) using (_×_)
open import Arithmetic.IntegerRational using (ι; isRingHomomorphism; +-homo)
open import Matrix.Determinant.Hom Z.+-*-commutativeRing QP.+-*-commutativeRing ι isRingHomomorphism using (det-hom)
import Matrix.Determinant Z.+-*-commutativeRing as DZ
import Matrix.Determinant QP.+-*-commutativeRing as DQ

ι-nat : ∀ n → ι (+ n) ≡ n × 1ℚ
ι-nat ℕ.zero = refl
ι-nat (ℕ.suc n) = trans (+-homo (+ 1) (+ n)) (cong (ℚ._+_ 1ℚ) (ι-nat n))

positive : ∀ x → + 0 ZB.< x → ∃ λ n → x ≡ + ℕ.suc n
positive (+ ℕ.zero) (ZB.+<+ ())
positive (+ ℕ.suc n) _ = n , refl

det-image : ∀ {n} (G : Fin n → Fin n → ℤ) (H : Fin n → Fin n → ℚ) →
  (∀ i j → H i j ≡ ι (G i j)) → + 0 ZB.< DZ.det G →
  ∃ λ k → DQ.det H ≡ ℕ.suc k × 1ℚ
det-image G H e pos with positive (DZ.det G) pos
... | k , eq = k , trans (trans (DQ.det-cong e) (sym (det-hom G))) (trans (cong ι eq) (ι-nat (ℕ.suc k)))
