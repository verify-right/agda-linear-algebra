{-# OPTIONS --safe --without-K #-}
-- Counting solutions of a decidable predicate in a list without repetitions.
--
-- If P has exactly one (resp. two distinct) solutions in a duplicate-free list L, then
-- #{x ∈ L : P x} is 1 (resp. 2).  Used for the fibres of y ↦ y² over a finite field.
module LinearAlgebra.UniqueListCount {A : Set} where

open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (does)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ; _+_)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs as AllPairs
open import Data.List.Membership.Propositional using (_∈_)
open import NumberTheory.TotientDivisorSum using (ind; ind-yes; ind-no)

module _ {P : A → Set} (P? : ∀ x → Dec (P x)) where

  count : List A → ℕ
  count [] = 0
  count (x ∷ L) = ind (does (P? x)) + count L

  count-zero : ∀ {L} → (∀ {x} → x ∈ L → ¬ P x) → count L ≡ 0
  count-zero {[]} h = refl
  count-zero {x ∷ L} h = trans (cong (_+ count L) (ind-no (P? x) (h (here refl))))
    (count-zero (λ z∈ → h (there z∈)))

  -- x ∉ L when x is distinct from every member of L.
  fresh : ∀ {x} {L : List A} → All (x ≢_) L → ∀ {z} → z ∈ L → x ≢ z
  fresh (x≢y All.∷ _) (here refl) = x≢y
  fresh (_ All.∷ f) (there z∈) = fresh f z∈

  count-one : ∀ {L p} → Unique L → p ∈ L → P p → (∀ {x} → x ∈ L → P x → x ≡ p) → count L ≡ 1
  count-one {y ∷ L} {p} (f AllPairs.∷ u) (here refl) Pp sol =
    trans (cong₂ _+_ (ind-yes (P? p) Pp) (count-zero (λ {z} z∈ Pz → fresh f z∈ (sym (sol (there z∈) Pz))))) refl
  count-one {y ∷ L} {p} (f AllPairs.∷ u) (there p∈) Pp sol =
    trans (cong (_+ count L) (ind-no (P? y) (λ Py → fresh f p∈ (sol (here refl) Py))))
      (count-one u p∈ Pp (λ z∈ Pz → sol (there z∈) Pz))

  count-two : ∀ {L p q} → Unique L → p ∈ L → q ∈ L → p ≢ q → P p → P q →
    (∀ {x} → x ∈ L → P x → (x ≡ p) ⊎ (x ≡ q)) → count L ≡ 2
  count-two {y ∷ L} {p} {q} (f AllPairs.∷ u) (here refl) (here refl) p≢q Pp Pq sol = ⊥-elim (p≢q refl)
  count-two {y ∷ L} {p} {q} (f AllPairs.∷ u) (here refl) (there q∈) p≢q Pp Pq sol =
    trans (cong₂ _+_ (ind-yes (P? p) Pp)
      (count-one u q∈ Pq (λ {z} z∈ Pz → go z∈ Pz (sol (there z∈) Pz)))) refl
    where
    go : ∀ {z} → z ∈ L → P z → (z ≡ p) ⊎ (z ≡ q) → z ≡ q
    go z∈ Pz (inj₁ z≡p) = ⊥-elim (fresh f z∈ (sym z≡p))
    go z∈ Pz (inj₂ z≡q) = z≡q
  count-two {y ∷ L} {p} {q} (f AllPairs.∷ u) (there p∈) (here refl) p≢q Pp Pq sol =
    trans (cong₂ _+_ (ind-yes (P? q) Pq)
      (count-one u p∈ Pp (λ {z} z∈ Pz → go z∈ Pz (sol (there z∈) Pz)))) refl
    where
    go : ∀ {z} → z ∈ L → P z → (z ≡ p) ⊎ (z ≡ q) → z ≡ p
    go z∈ Pz (inj₁ z≡p) = z≡p
    go z∈ Pz (inj₂ z≡q) = ⊥-elim (fresh f z∈ (sym z≡q))
  count-two {y ∷ L} {p} {q} (f AllPairs.∷ u) (there p∈) (there q∈) p≢q Pp Pq sol =
    trans (cong (_+ count L) (ind-no (P? y) (λ Py → go (sol (here refl) Py))))
      (count-two u p∈ q∈ p≢q Pp Pq (λ z∈ Pz → sol (there z∈) Pz))
    where
    go : (y ≡ p) ⊎ (y ≡ q) → ⊥
    go (inj₁ y≡p) = fresh f p∈ y≡p
    go (inj₂ y≡q) = fresh f q∈ y≡q
