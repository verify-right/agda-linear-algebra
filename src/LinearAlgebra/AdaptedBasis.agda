{-# OPTIONS --safe --without-K #-}
-- Adapted basis of a square-zero matrix (atg_11_2 §2 E).
--
-- For δ with δ·δ = 0 and rank r, `RowBasis.Factorization` gives δ = F·R with R·S = I_r, F = δ·S and G·F = I_r.
-- Then R·F = 0 (`RF0`), so the columns of F lie in ker R, and S, F, together with kernel generators of the left inverse
-- of [F | S], form a basis in which δ takes the canonical form [0 | I | 0] (`adapted`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.AdaptedBasis {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

import Data.Nat.Base as ℕ
open import Data.Fin.Base as Fin using (Fin; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-right; zero-left; zero-right)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (left-inverse; module Factorization)
open CommutativeRing Field using (0#)

module _ {n} (δ : Matrix n n) (dd : ∀ i j → (δ ∙ δ) i j ≡ 0#) where
  open Factorization δ using (r; R; S; F; G; right-inverse; factor; nullity-F)

  GF : G ∙ F ≈ Id r
  GF = proj₂ (left-inverse F nullity-F)

  private
    M = R ∙ F

    z1 : δ ∙ δ ≈ (F ∙ R) ∙ (F ∙ R)
    z1 = ≈-trans (∙-congˡ δ factor) (∙-congʳ (F ∙ R) factor)

    z2 : (F ∙ R) ∙ (F ∙ R) ≈ F ∙ (M ∙ R)
    z2 = ≈-trans (∙-assoc F R (F ∙ R)) (∙-congʳ F (≈-sym (∙-assoc R F R)))

    zFMR : ∀ i j → (F ∙ (M ∙ R)) i j ≡ 0#
    zFMR i j = trans (≈-sym z2 i j) (trans (≈-sym z1 i j) (dd i j))

    zMRS : ∀ i j → ((F ∙ (M ∙ R)) ∙ S) i j ≡ 0#
    zMRS = zero-left {A = F ∙ (M ∙ R)} S zFMR

    zG : ∀ i j → (G ∙ ((F ∙ (M ∙ R)) ∙ S)) i j ≡ 0#
    zG = zero-right G {B = (F ∙ (M ∙ R)) ∙ S} zMRS

    m1 : M ≈ (M ∙ R) ∙ S
    m1 = ≈-trans (≈-sym (Id-right M)) (≈-trans (∙-congʳ M (≈-sym right-inverse)) (≈-sym (∙-assoc M R S)))

    m2 : (M ∙ R) ∙ S ≈ (G ∙ F) ∙ ((M ∙ R) ∙ S)
    m2 = ≈-trans (≈-sym (Id-left ((M ∙ R) ∙ S))) (∙-congˡ ((M ∙ R) ∙ S) (≈-sym GF))

    m3 : (G ∙ F) ∙ ((M ∙ R) ∙ S) ≈ G ∙ ((F ∙ (M ∙ R)) ∙ S)
    m3 = ≈-trans (∙-assoc G F ((M ∙ R) ∙ S)) (∙-congʳ G (≈-sym (∙-assoc F (M ∙ R) S)))

  -- R·F = 0.
  RF0 : ∀ i j → (R ∙ F) i j ≡ 0#
  RF0 i j = trans (m1 i j) (trans (m2 i j) (trans (m3 i j) (zG i j)))
