{-# OPTIONS --safe --without-K #-}
-- Res(π, h) = N_d(h(x)) and N_(t·d)(h(x)) = Res(π, h)^t for a root x of a monic irreducible π.
--
-- Setting as in `FiniteFieldIrreducibleVieta`: f ∈ F_q[X] monic irreducible of degree d = suc ef,
-- K = F_{qⁿ} with d ∣ n, x ∈ K a root of π = mapP f.
-- The statements are not written out: their types are those of `FiniteFieldResultantNorm`.
-- Restating them in terms of this module's own names costs minutes and several GB of conversion
-- checking between copies of the same module application, so clients should use them as they are.
--   * `res-conjugates`: Res(π, h) = N_d(h(x)) for h with coefficients fixed by φ
--     (`FiniteFieldResultantNorm.res-conjugates` with the hypothesis `Vieta` proved).
--   * `norm-res`: N_(t·d)(h(x)) = Res(π, h)^t.
-- Res(π, h) is `Matrix.Resultant.res` for the monic polynomial with the coefficients of π.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.14 (roots of an
--   irreducible polynomial are conjugates) and Theorem 2.23 (norm as product of conjugates).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _*_; _^_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Data.Fin.Properties as FP
import LinearAlgebra.FiniteFieldTower as FFT

module LinearAlgebra.FiniteFieldIrreducibleResultant {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (f : List (Fin q)) (ef : ℕ) (I : FFT.Irreducible isFieldF inverseF 1≢0F f ef)
  (g : List (Fin q)) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p r : ℕ) (prime : Prime p) (card-F : q ≡ p ^ r)
  where

import LinearAlgebra.FiniteFieldIrreducibleVieta isFieldF inverseF 1≢0F f ef I g eg J p r prime card-F as V
open import LinearAlgebra.FiniteFieldTowerExtension isFieldF inverseF 1≢0F using (module TowerExtension)
open TowerExtension g eg J using (multF)
module PF = V.PF
module TG = V.TG
module PK = V.PK
module RN = V.RN
import Matrix.Resultant as Resultant
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open V using (_^ᴬ_)
norm = V.NC.norm V.p₀

module _ (char-F : multF p 𝟙 ≡ 𝟘) (d∣n : suc ef ∣ suc eg) (monic-f : PF.coeff f (suc ef) ≡ 𝟙) where

  module ForRoot (x : TG.K) (rx : V.IR.IsRoot x) where

    -- The types are those of `FiniteFieldResultantNorm`, inferred to avoid re-checking them.
    Vt = V.ForRoot.Vieta char-F d∣n monic-f x rx

    -- Res(π, h) = N_d(h(x)) for h with coefficients fixed by φ.
    res-conjugates : _
    res-conjugates = RN.res-conjugates (V.frob-add char-F d∣n monic-f) ef x {g = V.coeffπ} Vt

    -- N_(t·d)(h(x)) = Res(π, h)^t for h with coefficients fixed by φ.
    norm-res : _
    norm-res = RN.norm-res (V.frob-add char-F d∣n monic-f) ef x {g = V.coeffπ} Vt (V.ForRoot.x-period char-F d∣n monic-f x rx)
