{-# OPTIONS --safe --without-K #-}
-- Products of enumerations: if xs lists A and ys lists B (each element once), `cartesianProduct xs ys` lists A × B once.
open import Relation.Binary.Definitions using (DecidableEquality)
module Counting.ProductOnce {A B : Set} (_≟A_ : DecidableEquality A) (_≟B_ : DecidableEquality B) where

open import Data.Nat.Base using (ℕ; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.List.Base using (List; cartesianProduct)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; does; yes; no)
open import Relation.Nullary.Product using (_×-dec_)
open import Relation.Nullary.Decidable using (map′)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Probability.FixedWeight using (count; count-total; total; total-cong)
open import Probability.ListTotals using (total-cartesian; total-scale)

infix 4 _≟P_
_≟P_ : DecidableEquality (A × B)
(a , b) ≟P (a′ , b′) = map′ (λ { (refl , refl) → refl }) (λ e → cong proj₁ e , cong proj₂ e) (a ≟A a′ ×-dec b ≟B b′)

private
  ind : Bool → ℕ
  ind b = if b then 1 else 0

  ind-∧ : ∀ a b → ind (a ∧ b) ≡ ind a * ind b
  ind-∧ true true = refl
  ind-∧ true false = refl
  ind-∧ false b = refl

  does-P : ∀ (a a′ : A) (b b′ : B) → does ((a , b) ≟P (a′ , b′)) ≡ (does (a ≟A a′) ∧ does (b ≟B b′))
  does-P a a′ b b′ with a ≟A a′ | b ≟B b′
  ... | yes _ | yes _ = refl
  ... | yes _ | no _ = refl
  ... | no _ | _ = refl

-- Every pair occurs once in the product of two enumerations.
count-product-once : ∀ xs ys → (∀ a → count (λ y → does (y ≟A a)) xs ≡ 1) → (∀ b → count (λ y → does (y ≟B b)) ys ≡ 1) →
  ∀ (a : A) (b : B) → count (λ y → does (y ≟P (a , b))) (cartesianProduct xs ys) ≡ 1
count-product-once xs ys ex ey a b = trans (count-total (λ y → does (y ≟P (a , b))) (cartesianProduct xs ys))
  (trans (total-cartesian (λ y → ind (does (y ≟P (a , b)))) xs ys)
    (trans (total-cong outer xs) (trans (sym (count-total (λ y → does (y ≟A a)) xs)) (ex a))))
  where
  inner : ∀ x → total (λ y → ind (does ((x , y) ≟P (a , b)))) ys ≡ ind (does (x ≟A a))
  inner x = trans (total-cong (λ y → trans (cong ind (does-P x a y b)) (ind-∧ (does (x ≟A a)) (does (y ≟B b)))) ys)
    (trans (total-scale (ind (does (x ≟A a))) (λ y → ind (does (y ≟B b))) ys)
      (trans (cong (ind (does (x ≟A a)) *_) (trans (sym (count-total (λ y → does (y ≟B b)) ys)) (ey b))) (NP.*-identityʳ _)))
  outer : ∀ x → total (λ y → ind (does ((x , y) ≟P (a , b)))) ys ≡ ind (does (x ≟A a))
  outer = inner
