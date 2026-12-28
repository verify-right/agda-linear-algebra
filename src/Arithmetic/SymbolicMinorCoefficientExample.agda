{-# OPTIONS --safe --without-K #-}
-- Over ℤ with k = 2 variables, d = 2, A = [[1,2],[3,4]], B = [[5,6],[7,8]], w = (1,1), minors of order j = 1:
-- the (I,J) = ([0],[1]) entry of A diag(x₀,x₁) Bᵗ is A₀₀B₁₀ x₀ + A₀₁B₁₁ x₁ = 7 x₀ + 16 x₁.
-- The coefficient of x₁ (support (0,1)) is 16 and of x₀ (support (1,0)) is 7, from `coefficient-at-supp` and by
-- evaluation; the monomial x₀x₁ does not occur (`coefficient-off-supp`: (1,1) is not the support of a word of length 1).
module Arithmetic.SymbolicMinorCoefficientExample where

open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.Nat.Base using (z≤n)
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Vec.Base using (Vec; _∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Polynomial.Multivariate +-*-commutativeRing using (Multi)
open import Matrix.Compound (Multi 2) using (minor)
open import Polynomial.SquarefreeCoefficient +-*-commutativeRing using (sq; supp)
open import Arithmetic.SymbolicMinorContent +-*-commutativeRing using (coef)
open import Arithmetic.SymbolicMinorCoefficient +-*-commutativeRing 2

A B : Fin 2 → Fin 2 → ℤ
A zero zero = + 1
A zero (suc zero) = + 2
A (suc zero) zero = + 3
A (suc zero) (suc zero) = + 4
B zero zero = + 5
B zero (suc zero) = + 6
B (suc zero) zero = + 7
B (suc zero) (suc zero) = + 8

w : Fin 2 → ℤ
w _ = + 1

I J K₀ K₁ : Vec (Fin 2) 1
I = zero ∷ []
J = suc zero ∷ []
K₀ = zero ∷ []
K₁ = suc zero ∷ []

c₀ : coef A B w I J K₀ ≡ + 7
c₀ = refl

c₁ : coef A B w I J K₁ ≡ + 16
c₁ = refl

-- The coefficients of the polynomial entry, by the theorem and by direct evaluation.
at-x₀ : sq 2 (minor (AxBt A B w) I J) (supp K₀) ≡ + 7
at-x₀ = coefficient-at-supp A B w I J K₀ (z≤n , tt)

at-x₁ : sq 2 (minor (AxBt A B w) I J) (supp K₁) ≡ + 16
at-x₁ = coefficient-at-supp A B w I J K₁ (z≤n , tt)

at-x₁-eval : sq 2 (minor (AxBt A B w) I J) (false ∷ true ∷ []) ≡ + 16
at-x₁-eval = refl

at-x₀x₁ : sq 2 (minor (AxBt A B w) I J) (true ∷ true ∷ []) ≡ + 0
at-x₀x₁ = refl
