{-# OPTIONS --safe --without-K #-}
-- The projective line over 𝔽₂, over ℤ and modulo T⁵.
--
-- N_n = 2ⁿ + 1 and B = (3, 1, 2, 3, …). The Euler product has coefficients 2ⁿ⁺¹ − 1, and
-- (1 − T)(1 − 2T)·Z = 1 holds for them, so the hypothesis of `NumberTheory.FormalZetaRational` is satisfiable.
module FormalZetaExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using (List; []; _∷_; map; upTo)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import NumberTheory.FormalEulerProduct +-*-commutativeRing
open import Polynomial.ListRing +-*-commutativeRing using (coeff; _*ₚ_)

open Degree 4

B : ℕ → ℕ
B 1 = 3
B 2 = 1
B 3 = 2
B 4 = 3
B _ = 0

counts : map (pointCount B) (1 ∷ 2 ∷ 3 ∷ 4 ∷ []) ≡ 3 ∷ 5 ∷ 9 ∷ 17 ∷ []
counts = refl

coefficients : map (coeff (zeta B)) (upTo 5) ≡ + 1 ∷ + 3 ∷ + 7 ∷ + 15 ∷ + 31 ∷ []
coefficients = refl

denominator : map (coeff (zeta B *ₚ (+ 1 ∷ -[1+ 2 ] ∷ + 2 ∷ []))) (upTo 5) ≡ + 1 ∷ + 0 ∷ + 0 ∷ + 0 ∷ + 0 ∷ []
denominator = refl
