{-# OPTIONS --safe --without-K #-}
-- X-adic valuation over 𝔽₂[X]: v(X³ + X⁴) = 3 and v(1 + X) = 0,
-- computed by repeated exact division by X.
module Algebra.UniformizerValuationPolynomialExample where

open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using ([]; _∷_)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import Algebra.Polynomial.Base isField using (Poly; polyRing; _≈ₚ_; at; coeff)
open import Algebra.UniformizerValuation polyRing using (valuation)
import Algebra.UniformizerValuationPolynomial isField _≟_ inverse nontrivial as P

-- X³ + X⁴ and 1 + X.
a b : Poly
a = o ∷ o ∷ o ∷ i ∷ i ∷ []
b = i ∷ i ∷ []

a≢0 : ¬ (a ≈ₚ [])
a≢0 e with at e 3
... | ()

b≢0 : ¬ (b ≈ₚ [])
b≢0 e with at e 0
... | ()

v-a : valuation P.X-uniformizer a a≢0 ≡ 3
v-a = refl

v-b : valuation P.X-uniformizer b b≢0 ≡ 0
v-b = refl
