{-# OPTIONS --safe --without-K #-}
-- Smith prefixes of powers: gₖ(A)^m ∣ gₖ(A^m) over ℤ.
--
-- For a square integer matrix A write gₖ(X) for the product of the first k Smith factors of X
-- (`Integer.SmithPrefix.prefix`).  `Arithmetic.SmithProduct.prefix-mul` gives gₖ(X)·gₖ(Y) ∣ gₖ(XY); induction on the
-- exponent yields
--     gₖ(A)^(m+1) ∣ gₖ(A^(m+1))                                         (`prefix-pow`)
-- for k ≤ n, where `pow A m = A^(m+1)` and the Smith results of all powers are supplied by `res`.
-- Taking p-adic valuations, the sum of the k smallest Smith valuations of A^(m+1) is at least (m+1) times that of A.
-- This is the finite divisibility form of the inequality s_k(A^m) ≥ m·s_k(A) behind Mazur's inequality; the
-- identification of the normalized Smith type of a high power with the Newton type is not proved here.
module Arithmetic.SmithPower where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣-refl; ∣-trans; *-monoʳ-∣)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Integer.Smith using (Result)
open import Integer.SmithPrefix using (prefix)
open import Arithmetic.SmithProduct using (prefix-mul)

module _ {n} (A : Matrix n n) where

  pow : ℕ → Matrix n n
  pow zero = A
  pow (suc m) = A · pow m

gpow : ℤ → ℕ → ℤ
gpow g zero = g
gpow g (suc m) = g * gpow g m

module _ {n} {A : Matrix n n} (res : ∀ m → Result (pow A m)) where

  prefix-pow : ∀ m k → k ≤ n → gpow (+ prefix (Result.normal (res 0)) k) m ∣ + prefix (Result.normal (res m)) k
  prefix-pow zero k kn = ∣-refl
  prefix-pow (suc m) k kn = ∣-trans (*-monoʳ-∣ (+ prefix (Result.normal (res 0)) k) (prefix-pow m k kn)) (prefix-mul (res 0) (res m) (res (suc m)) k kn kn)
