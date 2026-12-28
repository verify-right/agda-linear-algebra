{-# OPTIONS --safe --without-K #-}
-- Every idempotent matrix over a finite field splits through a free module.
--
-- If E ∙ E = E over 𝔽_q, there are i : n × r and p : r × n with p ∙ i = I and i ∙ p = E (r = rank E).
-- Proof. `LinearAlgebra.RowBasis.Factorization` gives E = F ∙ R with R ∙ S = I and a left inverse G of F
-- (G ∙ F = I).  Then
--   R ∙ F  =  G ∙ (F ∙ R ∙ F ∙ R) ∙ S  =  G ∙ (E ∙ E) ∙ S  =  G ∙ E ∙ S  =  G ∙ F ∙ R ∙ S  =  I,
-- the first step because G ∙ F = I and R ∙ S = I.  So i = F, p = R split E, and `Matrix.SplitIdempotent` applies.
-- This is the field counterpart of `Matrix.SplitIdempotentSmith` (over ℤ); over ℤ/6 it fails
-- (`Matrix.SplitIdempotentRankOne`).  It is the elementary case of "projective modules over a field are free".
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Matrix.SplitIdempotentFiniteField {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → Σ (Fin q) λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-right)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (left-inverse; module Factorization)

-- Theorem. Idempotents over a finite field split.
split-idempotent : ∀ {n} (E : Matrix n n) → (E ∙ E) ≈ E →
  Σ ℕ λ r → Σ (Matrix n r) λ i → Σ (Matrix r n) λ p → (p ∙ i) ≈ Id r × (i ∙ p) ≈ E
split-idempotent {n} E idem = r , F , R , RF , ≈-sym factor
  where
  open Factorization E
  GF : (G ∙ F) ≈ Id r
  GF = proj₂ (left-inverse F nullity-F)

  -- (F ∙ R) ∙ (F ∙ R) = F ∙ ((R ∙ F) ∙ R)
  reassoc : ((F ∙ R) ∙ (F ∙ R)) ≈ (F ∙ ((R ∙ F) ∙ R))
  reassoc = ≈-trans (∙-assoc F R (F ∙ R))
    (∙-congʳ F (≈-sym (∙-assoc R F R)))

  -- G ∙ (F ∙ Y) = Y
  cancelG : ∀ {k} (Y : Matrix r k) → (G ∙ (F ∙ Y)) ≈ Y
  cancelG Y = ≈-trans (≈-sym (∙-assoc G F Y)) (≈-trans (∙-congˡ Y GF) (Id-left Y))

  -- (X ∙ R) ∙ S = X
  cancelS : (X : Matrix r r) → ((X ∙ R) ∙ S) ≈ X
  cancelS X = ≈-trans (∙-assoc X R S) (≈-trans (∙-congʳ X right-inverse) (Id-right X))

  EE : (E ∙ E) ≈ ((F ∙ R) ∙ (F ∙ R))
  EE = ≈-trans (∙-congˡ E factor) (∙-congʳ (F ∙ R) factor)

  -- T = G ∙ (E ∙ E) ∙ S, computed in two ways.
  T : Matrix r r
  T = (G ∙ (E ∙ E)) ∙ S

  T≈X : T ≈ (R ∙ F)
  T≈X = ≈-trans (∙-congˡ S (∙-congʳ G (≈-trans EE reassoc)))
          (≈-trans (∙-congˡ S (cancelG ((R ∙ F) ∙ R))) (cancelS (R ∙ F)))

  T≈I : T ≈ Id r
  T≈I = ≈-trans (∙-congˡ S (∙-congʳ G idem))
          (≈-trans (∙-congˡ S (∙-congʳ G factor))
            (≈-trans (∙-congˡ S (cancelG R)) right-inverse))

  RF : (R ∙ F) ≈ Id r
  RF = ≈-trans (≈-sym T≈X) T≈I
