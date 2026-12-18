{-# OPTIONS --safe --without-K #-}
-- Occurrences in filtered lists.
open import Data.Nat.Base using (ℕ; _+_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Counting.FilterLemmas {A : Set} (_≟A_ : DecidableEquality A) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; filterᵇ)
open import Relation.Nullary using (does; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Probability.FixedWeight using (count; count-total; total; total-cong)
open import Probability.ListTotals using (total-filterᵇ)
open import Probability.Multiset _≟A_ using (mult)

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

