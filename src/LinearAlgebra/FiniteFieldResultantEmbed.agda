{-# OPTIONS --safe --without-K #-}
-- The resultant commutes with the embedding F_q → K = F_q[X]/(g).
--
-- For P ∈ F[X] monic of degree e + 1 with lower coefficients c and h ∈ F[X],
--   `embed-res`: embed (Res_F(P, h)) = Res_K(mapP P, mapP h),
-- where Res_K uses the coefficients of mapP P. It is `Matrix.ResultantHom.res-hom` for the ring
-- homomorphism `embed` (`LinearAlgebra.FiniteFieldBaseChange.embed-hom`) and
-- coeff (mapP P) k = embed (coeff P k) (`map-coeff`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Data.List.Base using (List; map)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; sym; trans; cong; refl)
import LinearAlgebra.FiniteFieldTower as FFT

module LinearAlgebra.FiniteFieldResultantEmbed {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (g : List (Fin q)) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  where

import LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J as BC
import Algebra.Polynomial.Base isFieldF as PF
import Algebra.Polynomial.Base (FFT.Tower.isField isFieldF inverseF 1≢0F g eg J) as PK
import Matrix.Resultant as Resultant
import Matrix.ResultantHom as RH
module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J

-- The homomorphism data is abstract here, so that checking does not unfold the tower K.
private
  module Gen {S : Set} {_⊕′_ _⊗′_ : S → S → S} {⊖′_ : S → S} {𝟘′ 𝟙′ : S}
    (isS : IsCommutativeRing _≡_ _⊕′_ _⊗′_ ⊖′_ 𝟘′ 𝟙′) (e : Fin q → S)
    (e0 : e 𝟘 ≡ 𝟘′) (e1 : e 𝟙 ≡ 𝟙′)
    (e+ : ∀ a b → e (a ⊕ b) ≡ e a ⊕′ e b) (e* : ∀ a b → e (a ⊗ b) ≡ e a ⊗′ e b)
    (e- : ∀ a → e (⊖ a) ≡ ⊖′ e a) (m : ℕ) (c : ℕ → Fin q) (c′ : ℕ → S)
    (ec : ∀ k → e (c k) ≡ c′ k) (h : List (Fin q)) (h′ : List S) (eh : h′ ≡ map e h) where
    gen : e (Resultant.res isFieldF m c h) ≡ Resultant.res isS m c′ h′
    gen = trans (RH.res-hom isFieldF isS e e0 e1 e+ e* e- m c c′ ec h) (cong (Resultant.res isS m c′) (sym eh))

-- embed (Res_F(P, h)) = Res_K(mapP P, mapP h) for the monic polynomial with lower coefficients of P:
--   embed-res : ∀ m (P : PF.Poly) (h : List (Fin q)) →
--     TG.embed (Resultant.res isFieldF m (PF.coeff P) h) ≡
--     Resultant.res TG.isField m (PK.coeff (BC.mapP P)) (BC.mapP h)
-- The type is inferred: ascribing this statement makes Agda exhaust 8 GB (the conversion check against
-- the inferred type is the bottleneck), while the inferred application checks quickly.
embed-res : _
embed-res = λ m P h → Gen.gen TG.isField TG.embed TG.embed-zero TG.embed-one
  TG.embed-add TG.embed-mul BC.embed-neg m (PF.coeff P) (PK.coeff (BC.mapP P))
  (λ k → sym (BC.map-coeff P k)) h (BC.mapP h) refl

-- The same for an arbitrary coefficient function c: embed (Res_F(c, h)) = Res_K(embed ∘ c, mapP h).
embed-res-gen : _
embed-res-gen = λ m c h → Gen.gen TG.isField TG.embed TG.embed-zero TG.embed-one
  TG.embed-add TG.embed-mul BC.embed-neg m c (λ k → TG.embed (c k)) (λ k → refl) h (BC.mapP h) refl
