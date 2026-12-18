{-# OPTIONS --safe --without-K #-}
-- Descent along a periodic ring endomorphism σ of 𝔽_q (σ^(f+1) = id), given a trace-dual pair.
-- Tr x = x + σx + ⋯ + σ^f x. Hypothesis `dual`: b, c : Fin m → 𝔽_q with ∑ⱼ bⱼ·Tr(cⱼ·x) = x
-- for all x (a trace-dual basis; its existence is not proved here). For a vector y put
-- Tⱼ(y)ₖ = Tr(cⱼ·yₖ). Then
--   * `fixed`: σ fixes every entry of Tⱼ(y) (`LinearAlgebra.TwistedTrace.trace-fixed`);
--   * `reconstruct`: yₖ = ∑ⱼ bⱼ·Tⱼ(y)ₖ,
-- so every vector is an 𝔽_q-combination of σ-fixed vectors.
--
-- Migrated from agda-tensor-geometry's Algebra.FrobeniusDescent (no change to the
-- proofs): every import it uses already lives in this library. See
-- ATG-DESCENT-HANDOFF.md in agda-tensor-geometry for the coordination note.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FrobeniusDescent {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙) where

open import Data.Nat.Base using (suc)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; cong; sym)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; dot)
open CommutativeRing Field using (0#) renaming (_+_ to _⊞_; _*_ to _·_; +-abelianGroup to additive)
import LinearAlgebra.TwistedTrace as TT

module _ (σ : Fin q → Fin q) (σ-+ : ∀ a b → σ (a ⊞ b) ≡ σ a ⊞ σ b) (σ-0 : σ 0# ≡ 0#) (f : ℕ)
  (period : ∀ x → TT.pow additive σ (cong σ) σ-+ σ-0 (suc f) x ≡ x) where
  private module T = TT additive
  Tr : Fin q → Fin q
  Tr = T.tr σ (cong σ) σ-+ σ-0 (suc f)

  module _ {m : ℕ} (b c : Fin m → Fin q) (dual : ∀ x → dot b (λ j → Tr (c j · x)) ≡ x) where
    trace-vector : Fin m → ∀ {n} → Row n → Row n
    trace-vector j y k = Tr (c j · y k)

    fixed : ∀ j {n} (y : Row n) k → σ (trace-vector j y k) ≡ trace-vector j y k
    fixed j y k = T.trace-fixed σ (cong σ) σ-+ σ-0 (suc f) (c j · y k) (period (c j · y k))

    reconstruct : ∀ {n} (y : Row n) k → y k ≡ dot b (λ j → trace-vector j y k)
    reconstruct y k = sym (dual (y k))
