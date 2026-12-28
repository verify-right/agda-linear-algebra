{-# OPTIONS --safe --without-K #-}
-- A basis of the kernel of an integer matrix, with an integral left inverse.
--
-- For N : ℤ^m × n there are W : ℤ^n × r and M : ℤ^r × n with M·W = I, N·W = 0, and W·(M·y) = y for every
-- y with N·y = 0 (`kernel-basis`). Thus the columns of W are a basis of ker N, and M computes coordinates.
-- Proof. Let the columns of G generate ker N (`Arithmetic.IntegerKernelBasis`) and let G = J·F be the
-- saturation split of G (`Arithmetic.Saturation.saturate`); J has a left inverse P. Take W = J, M = P.
-- A generated vector y satisfies J·(P·y) = y. Conversely each column x of J has a positive multiple d·x
-- in ker N, so d·(N·x) = 0 and N·x = 0: the kernel is saturated because ℤ has no zero divisors.
-- Reference: M. Newman, Integral Matrices, Academic Press 1972, Ch. II (Smith normal form).
module Arithmetic.KernelBasis where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (zero)
open import Data.Integer.Base as ℤ using (+_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_; proj₂)
open import Relation.Binary.PropositionalEquality using (sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.SumIndependence ZP.+-*-commutativeRing using (InSpan)
open import Freyd.RingBridge ZP.+-*-commutativeRing using (zero-·)
open import Arithmetic.Saturation using (Split; Saturated; saturate; linear)
open import Arithmetic.IntegerKernelBasis using (rightKernel; rightKernel-sound; rightKernel-spans)

record KernelBasis {m n} (N : Matrix m n) : Set where
  field
    rank : ℕ
    W : Matrix n rank
    M : Matrix rank n
    retract : M · W ≋ I
    kills : N · W ≋ O
    spans : ∀ (y : Matrix n 1) → N · y ≋ O → W · (M · y) ≋ y

-- An element of the span is saturated, with multiple 1.
span-saturated : ∀ {m n} (A : Matrix m n) y → InSpan A y → Saturated A y
span-saturated A y (X , e) = 0 , X , λ i j → trans (e i j) (sym (ZP.*-identityʳ (y i j)))

-- From any generators G of the kernel and a saturation split of G.
from-generators : ∀ {m n k r} (N : Matrix m n) (G : Matrix n k) → N · G ≋ O →
  (∀ y → N · y ≋ O → InSpan G y) → Split G r → KernelBasis N
from-generators {r = r} N G zeroG gen s = record
  { rank = r ; W = J ; M = P ; retract = retract
  ; kills = λ i j → trans (·-cong {A = N} ≋-refl (λ l _ → sym (·-identityʳ J l j)) i j)
      (column (λ k _ → I k j) (include (λ k _ → I k j)) i zero)
  ; spans = λ y z → recover y (span-saturated G y (gen y z))
  }
  where
  open Split s
  -- N kills J·Z because it kills a positive multiple of it.
  column : ∀ (Z : Matrix r 1) → Saturated G (J · Z) → N · (J · Z) ≋ O
  column Z (d , X , e) i j = ZP.*-cancelʳ-≡ ((N · (J · Z)) i j) (+ 0) (+ suc d)
    (trans (sym (linear N (+ suc d) (J · Z) i j))
      (trans (·-cong {A = N} ≋-refl (≋-sym e) i j)
        (trans (sym (·-assoc N G X i j))
          (trans (·-cong {B = X} zeroG ≋-refl i j) (zero-· X i j)))))

kernel-basis : ∀ {m n} (N : Matrix m n) → KernelBasis N
kernel-basis {m} {n} N = from-generators N (K ᵀ) (λ i j → rightKernel-sound N j i) generated (saturate (K ᵀ))
  where
  K = proj₂ (rightKernel N)
  generated : ∀ y → N · y ≋ O → InSpan (K ᵀ) y
  generated y z = transpose (rightKernel-spans N (y ᵀ) (λ i j → z j i))
    where
    transpose : _ → InSpan (K ᵀ) y
    transpose (L , e) = L ᵀ , λ i j → trans (sum-cong-≋ (λ l → ZP.*-comm (K l i) (L j l))) (e j i)
