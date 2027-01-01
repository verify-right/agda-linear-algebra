{-# OPTIONS --safe --without-K #-}
-- A duplicate-free list whose elements lie in a list xs is not longer than xs.
--
-- Let us be duplicate-free (`AllPairs _≢_`) and suppose every element of us lies in xs.
-- Then length us ≤ length xs. Proof by induction on us. For the head y of us, xs contains y, so
-- xs = ys ++ y ∷ zs for some ys, zs. The list ys ++ zs has one element fewer than xs and contains
-- every element of the tail of us, because that tail does not contain y.
-- No decidability or finiteness is used.
-- This is the counting step for an injective map into a duplicate-free subfield list
-- (`FiniteFieldEmbeddingOnlyIf`).
open import Data.Nat.Base using (suc; _≤_; s≤s; z≤n)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-∃++)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (∃; _,_; _×_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; cong; subst)

module LinearAlgebra.DistinctListLength {A : Set} where

-- Splicing out the occurrence of y after ys: xs′ = ys ++ zs.
size-splice : ∀ (y : A) (ys zs : List A) → suc (length (ys ++ zs)) ≡ length (ys ++ y ∷ zs)
size-splice y [] zs = refl
size-splice y (x ∷ ys) zs = cong suc (size-splice y ys zs)

keep-splice : ∀ {y w : A} (ys zs : List A) → w ∈ (ys ++ y ∷ zs) → w ≢ y → w ∈ (ys ++ zs)
keep-splice [] zs (here refl) w≢y = ⊥-elim (w≢y refl)
keep-splice [] zs (there p) _ = p
keep-splice (x ∷ ys) zs (here refl) _ = here refl
keep-splice (x ∷ ys) zs (there p) w≢y = there (keep-splice ys zs p w≢y)

remove : ∀ {y : A} (xs : List A) → y ∈ xs → ∃ λ (xs′ : List A) →
  suc (length xs′) ≡ length xs × (∀ {w} → w ∈ xs → w ≢ y → w ∈ xs′)
remove {y} xs y∈xs with ys , zs , eq ← ∈-∃++ y∈xs = (ys ++ zs) , sized , kept
  where
  sized : suc (length (ys ++ zs)) ≡ length xs
  sized = subst (λ l → suc (length (ys ++ zs)) ≡ length l) (sym eq) (size-splice _ ys zs)
  kept : ∀ {w} → w ∈ xs → w ≢ y → w ∈ (ys ++ zs)
  kept {w} w∈xs w≢y = keep-splice ys zs (subst (w ∈_) eq w∈xs) w≢y

length≤ : ∀ (us xs : List A) → AllPairs _≢_ us → (∀ {w} → w ∈ us → w ∈ xs) → length us ≤ length xs
length≤ [] xs _ _ = z≤n
length≤ (y ∷ us) xs (y∉us ∷ distinct) incl with xs′ , sz , keep ← remove xs (incl (here refl)) =
  subst (λ n → suc (length us) ≤ n) sz
    (s≤s (length≤ us xs′ distinct (λ {w} w∈us → keep (incl (there w∈us)) (λ w≡y → All.lookup y∉us w∈us (sym w≡y)))))
