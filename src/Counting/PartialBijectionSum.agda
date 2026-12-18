{-# OPTIONS --safe --without-K #-}
-- Sums along a bijection between decidable subsets.
--
-- Let f : B → A and h : A → B, and let p : A → Bool and q : B → Bool select subsets A′ and B′ such that
--   q b ⇒ h (f b) = b  and  p (f b);        p a ⇒ f (h a) = a  and  q (h a).
-- Then f : B′ → A′ and h : A′ → B′ are inverse bijections, and for enumerations xs of A and ys of B (each element once)
--   Σ_{a ∈ xs, p a} g a  =  Σ_{b ∈ ys, q b} g (f b)                                    (`partial-bijection-sum`).
-- With g = 1 it equates the sizes of A′ and B′. It generalizes `Counting.InjectionSum` (q = true).
open import Data.Nat.Base using (ℕ; _+_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Counting.PartialBijectionSum {A B : Set} (_≟A_ : DecidableEquality A) (_≟B_ : DecidableEquality B)
  (f : B → A) (h : A → B) (p : A → Bool) (q : B → Bool)
  (hf : ∀ b → q b ≡ true → h (f b) ≡ b) (qp : ∀ b → q b ≡ true → p (f b) ≡ true)
  (pf : ∀ a → p a ≡ true → (f (h a) ≡ a) × (q (h a) ≡ true)) where

open import Data.List.Base using (List; []; _∷_; filterᵇ)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (does; yes; no)
open import Relation.Nullary.Decidable using (dec-true)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Probability.FixedWeight using (count; count-cong; count-total; total; total-cong)
open import Probability.ListTotals using (total-filterᵇ)
open import Probability.Multiset _≟A_ using (mult; reorder-map)
open import Counting.FilterLemmas _≟A_ using (mult-filter)
open import Counting.Finite using (does-⇔)

private
  total-zero : ∀ {X : Set} (zs : List X) → total (λ _ → 0) zs ≡ 0
  total-zero [] = refl
  total-zero (z ∷ zs) = total-zero zs

  bool-clash : true ≡ false → ∀ {X : Set} → X
  bool-clash ()

partial-bijection-sum : ∀ (g : A → ℕ) xs ys → (∀ a → mult a xs ≡ 1) → (∀ b → count (λ y → does (y ≟B b)) ys ≡ 1) →
  total (λ a → if p a then g a else 0) xs ≡ total (λ b → if q b then g (f b) else 0) ys
partial-bijection-sum g xs ys ex ey = trans (sym (total-filterᵇ p g xs))
  (trans (reorder-map g f (filterᵇ p xs) (filterᵇ q ys) fibre) (total-filterᵇ q (λ b → g (f b)) ys))
  where
  -- count over a filtered list = total of gated indicators.
  count-gated : ∀ (r : B → Bool) → count r (filterᵇ q ys) ≡ total (λ b → if q b then (if r b then 1 else 0) else 0) ys
  count-gated r = trans (count-total r (filterᵇ q ys)) (total-filterᵇ q (λ b → if r b then 1 else 0) ys)

  fibre : ∀ a → mult a (filterᵇ p xs) ≡ count (λ b → does (f b ≟A a)) (filterᵇ q ys)
  fibre a = trans (mult-filter p a xs) (go (p a) refl)
    where
    go : ∀ (r : Bool) → p a ≡ r → (if r then mult a xs else 0) ≡ count (λ b → does (f b ≟A a)) (filterᵇ q ys)
    go true e = trans (ex a) (sym (trans (count-gated (λ b → does (f b ≟A a))) (trans (total-cong pointwise ys) (trans (sym (count-total (λ y → does (y ≟B h a)) ys)) (ey (h a))))))
      where
      pf′ = pf a e
      pointwise : ∀ b → (if q b then (if does (f b ≟A a) then 1 else 0) else 0) ≡ (if does (b ≟B h a) then 1 else 0)
      pointwise b with b ≟B h a
      ... | yes refl = trans (cong (λ t → if t then (if does (f (h a) ≟A a) then 1 else 0) else 0) (proj₂ pf′))
        (cong (λ t → if t then 1 else 0) (dec-true (f (h a) ≟A a) (proj₁ pf′)))
      ... | no ne with q b in qb
      ...   | false = refl
      ...   | true with f b ≟A a
      ...     | no _ = refl
      ...     | yes fb = ⊥-elim (ne (trans (sym (hf b qb)) (cong h fb)))
    go false e = sym (trans (count-gated (λ b → does (f b ≟A a))) (trans (total-cong none ys) (total-zero ys)))
      where
      none : ∀ b → (if q b then (if does (f b ≟A a) then 1 else 0) else 0) ≡ 0
      none b with q b in qb
      ... | false = refl
      ... | true with f b ≟A a
      ...   | no _ = refl
      ...   | yes fb = bool-clash (trans (sym (trans (cong p (sym fb)) (qp b qb))) e)
