{-# OPTIONS --safe --without-K #-}
-- |G| = |im f|·|ker f| for a homomorphism f : G → H of groups on Fin a and
-- Fin b, with the image and the kernel given as duplicate-free lists.
--
-- Every fibre of f over an image point is a translate of the kernel
-- (`Probability.FiniteGroupHomomorphism.Hom.fibre-image`), and the fibres
-- partition G (`Probability.Finite.Map.fibres-total`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter I, §3
--   (G / ker f ≅ im f) and Proposition 2.2 (|G| = (G : H)·|H|). Mathlib:
--   `Subgroup.card_ker_mul_card_range` in Mathlib/GroupTheory/Index.lean.
open import Algebra.Structures using (IsGroup)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.PropositionalEquality using (_≡_)
module LinearAlgebra.AdditiveKernelImage {a b : ℕ}
  {_∙_ : Fin a → Fin a → Fin a} {ε : Fin a} {inv : Fin a → Fin a}
  {_∘_ : Fin b → Fin b → Fin b} {η : Fin b} {inv′ : Fin b → Fin b}
  (isGroupG : IsGroup _≡_ _∙_ ε inv) (isGroupH : IsGroup _≡_ _∘_ η inv′)
  (f : Fin a → Fin b) (f-hom : ∀ x y → f (x ∙ y) ≡ f x ∘ f y)
  where

open import Level using (0ℓ)
open import Algebra.Bundles using (Group)
open import Data.Nat.Base using (zero; suc; _*_)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (zero; suc)
open import Data.List.Relation.Unary.Any using (satisfied)
open import Data.Fin.Properties using (_≟_; any?)
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using (List; []; _∷_; length; filter; allFin; map)
open import Data.List.Properties using (map-tabulate)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (all-filter)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (allFin⁺; filter⁺)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; _≢_; module ≡-Reasoning)
open import Probability.Finite using (Finite; fin; elements; reequate; module Map; count-absent)
open import Probability.FixedWeight using (count; total)
open import Probability.ListTotals using (total-scale)
import Probability.FiniteGroupHomomorphism as FiniteHom

private
  G H : Group 0ℓ 0ℓ
  G = record { isGroup = isGroupG }
  H = record { isGroup = isGroupH }

  -- The finite structure of Fin n, over the equivalence proof of the group.
  FG : Finite (Group.setoid G)
  FG = reequate (fin a) (Group.isEquivalence G) (λ e → e) (λ e → e)

  FH : Finite (Group.setoid H)
  FH = reequate (fin b) (Group.isEquivalence H) (λ e → e) (λ e → e)

  module Hm = FiniteHom.Hom G H FG FH f (cong f) f-hom
  module F = Map FG FH f

  elements-fin : ∀ n → elements (fin n) ≡ allFin n
  elements-fin zero = refl
  elements-fin (suc n) = cong (zero ∷_) (trans (cong (map suc) (elements-fin n)) (map-tabulate (λ i → i) suc))

  length-filter-count : ∀ {A : Set} {P : Pred A 0ℓ} (P? : Decidable P) xs →
    length (filter P? xs) ≡ count (λ x → does (P? x)) xs
  length-filter-count P? [] = refl
  length-filter-count P? (x ∷ xs) with does (P? x)
  ... | Data.Bool.Base.true = cong suc (length-filter-count P? xs)
  ... | Data.Bool.Base.false = length-filter-count P? xs

kernel : List (Fin a)
kernel = filter (λ x → f x ≟ η) (allFin a)

private
  hit? : ∀ y → Dec (∃ λ x → f x ≡ y)
  hit? y = any? (λ x → f x ≟ y)

image : List (Fin b)
image = filter hit? (allFin b)

kernel-distinct : AllPairs _≢_ kernel
kernel-distinct = filter⁺ (λ x → f x ≟ η) (allFin⁺ a)

kernel-zero : All (λ x → f x ≡ η) kernel
kernel-zero = all-filter (λ x → f x ≟ η) (allFin a)

image-distinct : AllPairs _≢_ image
image-distinct = filter⁺ hit? (allFin⁺ b)

image-preimages : All (λ y → ∃ λ x → f x ≡ y) image
image-preimages = all-filter hit? (allFin b)

private
  fibre-kernel : F.fibre η ≡ length kernel
  fibre-kernel = sym (trans (length-filter-count (λ x → f x ≟ η) (allFin a))
    (cong (count (λ x → does (f x ≟ η))) (sym (elements-fin a))))

  f-ε : f ε ≡ η
  f-ε = identityʳ-unique (f ε) (f ε) (trans (sym (f-hom ε ε)) (cong f (Group.identityˡ G ε)))
    where open import Algebra.Properties.Group H using (identityʳ-unique)

  fibre-size : ∀ y → F.fibre y ≡ (if does (hit? y) then 1 else 0) * length kernel
  fibre-size y with hit? y
  ... | yes (x , refl) = trans (Hm.fibre-image x)
    (trans (cong F.fibre refl) (trans fibre-kernel (sym (ℕP.*-identityˡ _))))
  ... | no none = count-absent (λ x → f x ≟ y) (elements (fin a)) (λ found → none (satisfied found))

card-image-kernel : a ≡ length image * length kernel
card-image-kernel = begin
  a
    ≡⟨ sym (trans (cong length (elements-fin a)) (Data.List.Properties.length-tabulate (λ i → i))) ⟩
  length (elements (fin a))
    ≡⟨ sym F.fibres-total ⟩
  total F.fibre (elements (fin b))
    ≡⟨ Finite.sum-cong (fin b) (λ y → trans (fibre-size y) (ℕP.*-comm (indicator y) (length kernel))) ⟩
  total (λ y → length kernel * indicator y) (elements (fin b))
    ≡⟨ total-scale (length kernel) indicator (elements (fin b)) ⟩
  length kernel * total indicator (elements (fin b))
    ≡⟨ cong (length kernel *_) (sym (trans (length-filter-count hit? (allFin b))
         (trans (cong (count (λ y → does (hit? y))) (sym (elements-fin b)))
           (count-total (λ y → does (hit? y)) (elements (fin b)))))) ⟩
  length kernel * length image
    ≡⟨ ℕP.*-comm (length kernel) (length image) ⟩
  length image * length kernel ∎
  where
  open ≡-Reasoning
  open import Probability.FixedWeight using (count-total)
  import Data.List.Properties
  indicator : Fin b → ℕ
  indicator y = if does (hit? y) then 1 else 0
