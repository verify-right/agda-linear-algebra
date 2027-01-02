{-# OPTIONS --safe --without-K #-}
-- Res(π, mapP h₀) = N_d(h₀(x)) and N_(t·d)(h₀(x)) = Res(π, mapP h₀)^t for h₀ ∈ F_q[X]: the
-- specialisation of `FiniteFieldIrreducibleResultant` to polynomials over the base field, whose
-- coefficients are fixed by φ (`FiniteFieldIrreducibleVieta.fixed-map`). Kept in a module of its
-- own because inlining the proofs in clients is expensive.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _*_; _^_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import LinearAlgebra.FiniteFieldTower as FFT

module LinearAlgebra.FiniteFieldIrreducibleResultantMap {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (f : List (Fin q)) (ef : ℕ) (I : FFT.Irreducible isFieldF inverseF 1≢0F f ef)
  (g : List (Fin q)) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p r : ℕ) (prime : Prime p) (card-F : q ≡ p ^ r)
  where

import LinearAlgebra.FiniteFieldIrreducibleVieta isFieldF inverseF 1≢0F f ef I g eg J p r prime card-F as V
import LinearAlgebra.FiniteFieldIrreducibleResultant isFieldF inverseF 1≢0F f ef I g eg J p r prime card-F as R
open import LinearAlgebra.FiniteFieldTowerExtension isFieldF inverseF 1≢0F using (module TowerExtension)
open TowerExtension g eg J using (multF)
module PF = V.PF
module TG = V.TG

module _ (char-F : multF p 𝟙 ≡ 𝟘) (d∣n : suc ef ∣ suc eg) (monic-f : PF.coeff f (suc ef) ≡ 𝟙) where

  module ForRoot (x : TG.K) (rx : V.IR.IsRoot x) where

    -- Res(π, mapP h₀) = N_d(h₀(x)).
    res-conjugates-map : ∀ (h₀ : List (Fin q)) → _
    res-conjugates-map h₀ = R.ForRoot.res-conjugates char-F d∣n monic-f x rx (V.BC.mapP h₀) (V.ForRoot.fixed-map char-F d∣n monic-f x rx h₀)

    -- N_(t·d)(h₀(x)) = Res(π, mapP h₀)^t.
    norm-res-map : ∀ (h₀ : List (Fin q)) → _
    norm-res-map h₀ = R.ForRoot.norm-res char-F d∣n monic-f x rx (V.BC.mapP h₀) (V.ForRoot.fixed-map char-F d∣n monic-f x rx h₀)
