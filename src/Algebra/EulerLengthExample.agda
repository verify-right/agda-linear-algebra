{-# OPTIONS --safe --without-K #-}
-- Finite length cannot be dropped from `Algebra.EulerLength.additive`.
--
-- 0 → ℤ[0] → (2 : ℤ → ℤ) → ℤ[1] → 0 is exact in each degree, but the 2-primary characteristics are 0, 1 and 0:
-- the middle complex has homology ℤ/2, and each outer one has homology ℤ, whose torsion length is 0.
module Algebra.EulerLengthExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Primality using (prime?)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym)
open import Integer.EuclideanInstance using (euclidean; measure)
open import Integer.WeakKernel using (integerWeakKernel)
open import Algebra.UniformizerValuationInteger 0 (toWitness {a? = prime? 2} _) using (ℤ-uniformizer)
open import Algebra.EulerLength ZP.+-*-commutativeRing euclidean measure integerWeakKernel ℤ-uniformizer

-- X₁ holds ℤ[0], X₂ holds ℤ[1].
dimA dimB dimC : ℕ → ℕ
dimA 1 = 1
dimA _ = 0
dimB 1 = 1
dimB 2 = 1
dimB _ = 0
dimC 2 = 1
dimC _ = 0

A B C : Complex
A = record { dim = dimA ; d = λ _ _ _ → + 0
  ; d² = λ { 0 _ () ; 1 () _ ; 2 () _ ; (suc (suc (suc _))) () _ } }
B = record { dim = dimB ; d = λ _ _ _ → + 2
  ; d² = λ { 0 _ () ; 1 () _ ; 2 () _ ; (suc (suc (suc _))) () _ } }
C = record { dim = dimC ; d = λ _ _ _ → + 0
  ; d² = λ { 0 _ () ; 1 () _ ; 2 () _ ; (suc (suc (suc _))) () _ } }

private
  *1+0 : ∀ x → x ℤ.* + 1 ℤ.+ + 0 ≡ x
  *1+0 x = trans (ZP.+-identityʳ _) (ZP.*-identityʳ x)

sequence : ShortExact A B C
sequence = record
  { inc = λ _ _ _ → + 1
  ; pro = λ _ _ _ → + 1
  ; inc-chain = λ { 0 _ () ; 1 () _ ; 2 () _ ; (suc (suc (suc _))) () _ }
  ; pro-chain = λ { 0 _ () ; 1 _ () ; 2 () _ ; (suc (suc (suc _))) () _ }
  ; composite = λ { 0 () _ ; 1 _ () ; 2 () _ ; (suc (suc (suc _))) () _ }
  ; injective = λ { 0 _ _ _ () ; 1 V e i zero → trans (sym (*1+0 (V i zero))) (e i zero) ; 2 _ _ _ () ; (suc (suc (suc _))) _ _ _ () }
  ; exact = λ { 0 _ _ → (λ _ ()) , λ _ ()
      ; 1 V _ → V , λ { i zero → *1+0 (V i zero) }
      ; 2 V e → (λ _ ()) , λ { i zero → sym (trans (sym (*1+0 (V i zero))) (e i zero)) }
      ; (suc (suc (suc _))) _ _ → (λ _ ()) , λ _ () }
  ; surjective = λ { 0 → (λ ()) , λ () ; 1 → (λ ()) , λ () ; 2 → (λ _ _ → + 1) , λ { zero zero → refl }
      ; (suc (suc (suc _))) → (λ ()) , λ () }
  }

χA : χ A 2 ≡ + 0
χA = refl

χB : χ B 2 ≡ + 1
χB = refl

χC : χ C 2 ≡ + 0
χC = refl

not-additive : ¬ (χ B 2 ≡ χ A 2 ℤ.+ χ C 2)
not-additive ()

-- The hypotheses of `additive` hold for B, and fail for A.
finite-B : FiniteLength B 0
finite-B = refl

infinite-A : ¬ (FiniteLength A 0)
infinite-A ()
