{-# OPTIONS --safe --without-K #-}
-- ℤ[φ] as the quadratic order ω² = tω − n with t = 1, n = −1.
--
-- `Ring.QuadraticOrder` (agda-polynomial-algebra) builds R[ω]/(ω² − tω + n)
-- for any commutative ring R with a setoid equality. `Algebra.GoldenInteger`
-- fixes R = ℤ with propositional equality on pairs, which is what the
-- descent in `Algebra.GoldenEuclid` uses. `toQ` is a ring isomorphism
-- onto the quadratic order: it preserves products (`toQ-⊗`), the norm
-- (`toQ-norm`) and the conjugate (`toQ-conj`); it is bijective by
-- construction. Results proved for `Ring.QuadraticOrder` (conj-norm,
-- norm-*, trace, Cayley–Hamilton) therefore apply to ℤ[φ], and
-- `Algebra.QuadraticAlgebra` computes the same norm through the regular
-- representation (`Algebra.GoldenEuclid.norm-agrees`).
module Algebra.GoldenBridge where

open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; -_; _-_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.GoldenInteger using (G; _⊗_)
open import Algebra.GoldenEuclid using (N; conj)
import Ring.QuadraticOrder ZP.+-*-commutativeRing (+ 1) (- + 1) as QO
open QO using (_+ω_)

toQ : G → QO.Q
toQ (u , v) = u +ω v

private
  m₀ : ∀ u v x y → u * x + v * y ≡ u * x - (- + 1) * (v * y)
  m₀ = solve-∀
  m₁ : ∀ u v x y → u * y + v * x + v * y ≡ u * y + v * x + (+ 1) * (v * y)
  m₁ = solve-∀
  n₀ : ∀ u v → u * u + u * v - v * v ≡ u * u + (+ 1) * (u * v) + (- + 1) * (v * v)
  n₀ = solve-∀
  c₀ : ∀ u v → u + v ≡ u + (+ 1) * v
  c₀ = solve-∀

toQ-⊗ : ∀ z w → toQ (z ⊗ w) QO.≋ (toQ z QO.⊗ toQ w)
toQ-⊗ (u , v) (x , y) = m₀ u v x y , m₁ u v x y

toQ-norm : ∀ z → QO.norm (toQ z) ≡ N z
toQ-norm (u , v) = P.sym (n₀ u v)

toQ-conj : ∀ z → QO.conj (toQ z) QO.≋ toQ (conj z)
toQ-conj (u , v) = P.sym (c₀ u v) , P.refl
