{-# OPTIONS --safe --without-K #-}
-- Sums along an injection with decidable image.
--
-- Let f : B → A have a left inverse h (h (f b) = b), and let p : A → Bool decide the image: p a = true exactly when
-- f (h a) = a. If xs enumerates A and ys enumerates B (every element exactly once), then for every g : A → ℕ
--   Σ_{a ∈ xs, p a} g a  =  Σ_{b ∈ ys} g (f b)                                  (`injection-sum`).
-- It generalizes `Multiset.bijection` (p = true) to injections, e.g. to the matrices whose rows lie in a kernel.
open import Data.Nat.Base using (ℕ; _+_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Counting.InjectionSum {A B : Set} (_≟A_ : DecidableEquality A) (_≟B_ : DecidableEquality B)
  (f : B → A) (h : A → B) (hf : ∀ b → h (f b) ≡ b) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; filterᵇ)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Probability.FixedWeight using (count; count-cong; count-none; total; total-cong; count-total)
open import Probability.ListTotals using (total-filterᵇ)
open import Probability.Multiset _≟A_ using (mult; reorder-map)
open import Counting.Finite using (does-⇔)

private
  both0 : ∀ (p r : Bool) → (if p then 0 else 0) ≡ (if r then 0 else 0)
  both0 true true = refl
  both0 true false = refl
  both0 false true = refl
  both0 false false = refl

  -- Occurrences of a in a filtered list.
  mult-filter : ∀ (p : A → Bool) a xs → mult a (filterᵇ p xs) ≡ (if p a then mult a xs else 0)
  mult-filter p a xs = trans (count-total (λ y → does (y ≟A a)) (filterᵇ p xs))
    (trans (total-filterᵇ p (λ y → if does (y ≟A a) then 1 else 0) xs)
      (trans (total-cong pw xs) (trans (scale (p a)) (cong (λ c → if p a then c else 0) (sym (count-total (λ y → does (y ≟A a)) xs))))))
    where
    pw : ∀ x → (if p x then (if does (x ≟A a) then 1 else 0) else 0) ≡ (if p a then (if does (x ≟A a) then 1 else 0) else 0)
    pw x with x ≟A a
    ... | yes refl = refl
    ... | no _ = both0 (p x) (p a)
    scale : ∀ r → total (λ x → if r then (if does (x ≟A a) then 1 else 0) else 0) xs ≡ (if r then total (λ x → if does (x ≟A a) then 1 else 0) xs else 0)
    scale true = refl
    scale false = total-zero xs
      where
      total-zero : ∀ (ys : List A) → total (λ _ → 0) ys ≡ 0
      total-zero [] = refl
      total-zero (y ∷ ys) = total-zero ys

-- The main lemma. p decides the image of f; xs and ys list A and B with every element once.
module _ (p : A → Bool) (pf : ∀ a → p a ≡ true → f (h a) ≡ a) (pt : ∀ a → f (h a) ≡ a → p a ≡ true) where
  injection-sum : ∀ (g : A → ℕ) xs ys → (∀ a → mult a xs ≡ 1) → (∀ b → count (λ y → does (y ≟B b)) ys ≡ 1) →
    total (λ a → if p a then g a else 0) xs ≡ total (λ b → g (f b)) ys
  injection-sum g xs ys ex ey = trans (sym (total-filterᵇ p g xs)) (reorder-map g f (filterᵇ p xs) ys fibre)
    where
    fibre : ∀ a → mult a (filterᵇ p xs) ≡ count (λ b → does (f b ≟A a)) ys
    fibre a = trans (mult-filter p a xs) (go a (p a) refl)
      where
      go : ∀ a (r : Bool) → p a ≡ r → (if r then mult a xs else 0) ≡ count (λ b → does (f b ≟A a)) ys
      go a true e = trans (cong (λ t → t) (ex a)) (sym (trans (count-cong agree ys) (ey (h a))))
        where
        agree : ∀ b → does (f b ≟A a) ≡ does (b ≟B h a)
        agree b = does-⇔ (λ fb → trans (sym (hf b)) (cong h fb)) (λ bh → trans (cong f bh) (pf a e)) (f b ≟A a) (b ≟B h a)
      go a false e = sym (count-none (λ b → does (f b ≟A a)) none ys)
        where
        none : ∀ b → does (f b ≟A a) ≡ false
        none b with f b ≟A a
        ... | no _ = refl
        ... | yes fb = ⊥-elim (bool-clash (trans (sym (pt a (trans (cong f (trans (cong h (sym fb)) (hf b))) fb))) e))
          where
          bool-clash : true ≡ false → _
          bool-clash ()
