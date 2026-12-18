{-# OPTIONS --safe --without-K #-}
-- Quotient coordinates for W = ker A (atg_11_2 §1 Case A).
--
-- For A : m × n over a finite field, `RowBasis.Factorization` gives R : r × n and S : n × r with R·S = I_r and A = F·R,
-- F = A·S, G·F = I_r. Hence R = G·A, and ker R = ker A (`kernel-R⇔kernel-A`): R is a quotient map V → V/W with W = ker A
-- and S is a section. For a matrix d preserving W, `induced` gives the operator d̄ = R·d·S on V/W with R·d = d̄·R, and
-- d̄·d̄ = 0 whenever d·d = 0 (`QuotientOperator`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.QuotientPresentation {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; _×_; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-sym)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (left-inverse; module Factorization)
open import LinearAlgebra.QuotientOperator isField inverse nontrivial
  using (actR; dbar; intertwine; induced-square-zero)
open CommutativeRing Field using (0#; zeroʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to sum-zero)

private
  dot-congˡ : ∀ {n} (r s x : Row n) → (∀ i → r i ≡ s i) → dot r x ≡ dot s x
  dot-congˡ r s x e = trans (dot-sym r x) (trans (dot-cong x e) (dot-sym x s))

  dot-zeroʳ : ∀ {n} (r x : Row n) → (∀ i → x i ≡ 0#) → dot r x ≡ 0#
  dot-zeroʳ {n} r x z = trans (sum-cong-≋ {n} (λ i → trans (cong (CommutativeRing._*_ Field (r i)) (z i)) (zeroʳ (r i)))) (sum-zero n)

module _ {m n} (A : Matrix m n) where
  open Factorization A using (r; R; S; F; G; right-inverse; factor; nullity-F)

  private
    GF : G ∙ F ≈ Id r
    GF = proj₂ (left-inverse F nullity-F)

  -- R = G·A.
  R≈GA : R ≈ G ∙ A
  R≈GA = ≈-trans (≈-sym (≈-trans (∙-congˡ R GF) (Id-left R))) (≈-trans (∙-assoc G F R) (∙-congʳ G (≈-sym factor)))

  kernel-R⇒A : ∀ x → Kernel R x → Kernel A x
  kernel-R⇒A x kr i = trans (dot-congˡ (A i) ((F ∙ R) i) x factor′)
    (trans (Product.assoc F R i x) (dot-zeroʳ (F i) _ kr))
    where factor′ = λ j → factor i j

  kernel-A⇒R : ∀ x → Kernel A x → Kernel R x
  kernel-A⇒R x ka c = trans (dot-congˡ (R c) ((G ∙ A) c) x (R≈GA c))
    (trans (Product.assoc G A c x) (dot-zeroʳ (G c) _ ka))

  -- Case A: for d preserving ker A, the induced operator on V/ker A.
  module _ (d : Matrix n n) (inv : ∀ w → Kernel A w → Kernel A (actR d w)) where
    inv′ : ∀ w → Kernel R w → Kernel R (actR d w)
    inv′ w kw = kernel-A⇒R _ (inv w (kernel-R⇒A w kw))

    induced-intertwine : R ∙ d ≈ dbar R S d right-inverse inv′ ∙ R
    induced-intertwine = intertwine R S d right-inverse inv′

    induced-sq : (∀ i j → (d ∙ d) i j ≡ 0#) → ∀ i j → (dbar R S d right-inverse inv′ ∙ dbar R S d right-inverse inv′) i j ≡ 0#
    induced-sq = induced-square-zero R S d right-inverse inv′
