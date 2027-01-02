{-# OPTIONS --safe --without-K #-}
-- N_(t·d)(h₀ x) = embed (Res_F(π, h₀))^t for h₀ ∈ F[X], π monic irreducible of degree d over F = F_q and a root x
-- of π in K = F[X]/(g). The resultant is a determinant over F; `FiniteFieldIrreducibleResultantMap.norm-res-map`
-- states the same identity with the determinant over K. Instance of `FiniteFieldNormResultantBase.Base.norm-res-hom`
-- at the Frobenius map, with π = Π (X − x^(qⁱ)) from `FiniteFieldIrreducibleVieta`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym)
import LinearAlgebra.FiniteFieldTower as FFT

module LinearAlgebra.FiniteFieldIrreducibleResultantBase {q : ℕ}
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
open TowerExtension g eg J using (multF; module Frobenius)
open import LinearAlgebra.FiniteFieldSubfield isFieldF inverseF 1≢0F g eg J using (frob^)
module PF = V.PF
module TG = V.TG
import Matrix.Resultant as Resultant
import Data.Fin.Properties as FinP
import LinearAlgebra.MonicRootFactorization TG.isField FinP._≟_ TG.inverse TG.nontrivial as MRF
import LinearAlgebra.FiniteFieldNormResultantStatement TG.isField TG.inverse TG.nontrivial as NS
import LinearAlgebra.FiniteFieldNormResultantBase TG.isField TG.inverse TG.nontrivial as NG

module _ (char-F : multF p 𝟙 ≡ 𝟘) (d∣n : suc ef ∣ suc eg) (monic-f : PF.coeff f (suc ef) ≡ 𝟙) where

  open Frobenius p r prime card-F char-F using (frob-+)

  module ForRoot (x : TG.K) (rx : V.IR.IsRoot x) where

    VR : _
    VR = V.ForRoot.π-product char-F d∣n monic-f x rx
    MT : _
    MT = MRF.monic-tail ef V.π (V.monic-π char-F d∣n monic-f)
    PR : _
    PR = V.ForRoot.period char-F d∣n monic-f x rx
    module G = NG.Base q V.p₀ V.q≡ TG.frob (λ _ → refl) frob-+ frob^ (λ _ → refl) (λ _ _ → refl)
      isFieldF TG.embed TG.embed-zero TG.embed-one TG.embed-add TG.embed-mul V.BC.embed-neg TG.embed-fixed

    norm-res-base : ∀ (h₀ : List (Fin q)) →
      NS.NormRes V.p₀ ef (V.PK.eval (V.BC.mapP h₀) x) (TG.embed (Resultant.res isFieldF ef (PF.coeff f) h₀))
    norm-res-base h₀ = G.norm-res-hom ef x (PF.coeff f) V.coeffπ (λ k → sym (V.BC.map-coeff f k)) V.π MT VR PR h₀ (V.BC.mapP h₀) refl
