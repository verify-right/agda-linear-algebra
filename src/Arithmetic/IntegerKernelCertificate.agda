{-# OPTIONS --safe --without-K #-}
-- BC-6: integer kernel basis of an integer matrix A (m × n), by Smith elimination, with denominator clearing.
--   K = proj₂ (rightKernel A)         rows are integer solutions of A v = 0          (rightKernel-sound)
--   every integer solution is an integer combination of the rows of K                (rightKernel-spans)
--   the rows of K at the zero rows of the Smith form of Aᵀ are independent over ℤ     (rightKernel-independent)
--   every rational solution is (an integer combination of rows of K) / d, d > 0      (below)
module Arithmetic.IntegerKernelCertificate where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Rational.Unnormalised.Base using (ℚᵘ; _≃_; _/_; 0ℚᵘ; _*_)
import Data.Rational.Unnormalised.Properties as QP
open import Data.Product.Base using (∃; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
import Matrix.Base as MB
module ZM = MB (CommutativeRing.semiring ZP.+-*-commutativeRing)
module QM = MB (CommutativeRing.semiring QP.+-*-commutativeRing)
open import Arithmetic.IntegerKernelBasis
open import Arithmetic.IntegerDenominatorClearing using (ι; clear-denominators)

-- A rational vector killed by A is a rational combination of kernel rows with a common denominator.
rational-kernel-combination : ∀ {m n} (A : ZM.Matrix m n) (x : Fin n → ℚᵘ) →
  (∀ j → QM.sum (λ l → ι (A j l) * x l) ≃ 0ℚᵘ) →
  ∃ λ (d : ℕ) → ∃ λ (c : Fin (proj₁ (rightKernel A)) → ℤ) →
    ∀ i → x i ≃ ZM.sum (λ q → c q ℤ.* proj₂ (rightKernel A) q i) / ℕ.suc d
rational-kernel-combination A x Ax with clear-denominators A x Ax
... | d , v , cx , Av = d , c , λ i → subst (λ t → x i ≃ t / ℕ.suc d) (sym (proj₂ spans zero i)) (cx i)
  where
  open import Data.Fin.Base using (zero)
  spans = rightKernel-spans {_} {_} {1} A (λ _ → v) (λ _ j → Av j)
  c = proj₁ spans zero
