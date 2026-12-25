{-# OPTIONS --safe --without-K #-}
-- Instance of `LinearAlgebra.FrobeniusDescentCocycleExact.descent` over 𝔽₄ (`Algebra.F4`).
--
-- σ(x) = x² has exact order 2 on 𝔽₄ (d = f + 1 with f = 1), n = 1 and A = (ω).
-- F_A(x) = ω·x², so F_A²(x) = ω·ω²·x⁴ = x. `descent` then yields a nonzero C with A·σ(C) = C
-- and the reconstruction v = Σⱼ bⱼ·tr(cⱼ·v) over the F_A-fixed vectors. The case A = (1) is
-- the Artin–Schreier setting of `LinearAlgebra.ArtinSchreierF4`. A regression check of the
-- hypotheses of `descent`, not a new result.
module LinearAlgebra.FrobeniusDescentF4 where

open import Data.Nat.Base using (suc)
open import Data.Fin.Base using (Fin; zero; toℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Data.Empty using (⊥)
open import Algebra.F4

σ : K → K
σ x = x *₄ x

σ0 : σ k0 ≡ k0
σ0 = refl
σ1 : σ k1 ≡ k1
σ1 = refl
σ+ : ∀ a b → σ (a +₄ b) ≡ σ a +₄ σ b
σ+ = law2 (λ a b → σ (a +₄ b)) (λ a b → σ a +₄ σ b)
σ* : ∀ a b → σ (a *₄ b) ≡ σ a *₄ σ b
σ* = law2 (λ a b → σ (a *₄ b)) (λ a b → σ a *₄ σ b)

nontrivial₄ : _≢_ {A = K} k1 k0
nontrivial₄ ()

import LinearAlgebra.FrobeniusDescentCocycleExact {4} isField₄ inverse₄ nontrivial₄ σ σ0 σ1 σ+ σ* 1 1 as D
open import LinearAlgebra.FrobeniusDescentCocycle {4} isField₄ inverse₄ nontrivial₄ σ σ0 σ1 σ+ σ* 1 1
  using (iterateF)
import LinearAlgebra.CyclicTrace {K} isField₄ σ σ0 σ1 σ+ σ* as C

σ²≡id : ∀ x → C.pow 2 x ≡ x
σ²≡id = law1 (λ x → C.pow 2 x) (λ x → x)

open import LinearAlgebra.FiniteTrace {4} isField₄ inverse₄ σ σ0 σ1 σ+ σ* 1 using (Minimal)

minimal : Minimal
minimal zero h = nontriv (h kω)
  where nontriv : σ kω ≡ kω → ⊥
        nontriv ()

open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import LinearAlgebra.Elimination isField₄ (_≟_ {4}) inverse₄ using (_≐_)

-- A = (ω): F_A²(x) = ω·σ(ω·σ(x)) = ω·ω²·x⁴ = x.
A : Fin 1 → Fin 1 → K
A _ _ = kω

period : ∀ (x : Fin 1 → K) → _≐_ {1} (iterateF A 2 x) x
period x zero with x zero
... | k0 = refl
... | k1 = refl
... | kω = refl
... | kω+1 = refl

fixed = D.descent σ²≡id minimal A (λ x → period x)
