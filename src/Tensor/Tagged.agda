{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.Tagged {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_×_; _,_)
import Data.Empty
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as E using (_≡_; _≢_)
open import Matrix.Base semiring using (sum; sum-cong-≋; sum-zero)

single : ∀ {n} (i : Fin n) (f : Fin n → Carrier) → (∀ u → u ≢ i → f u ≈ 0#) → sum f ≈ f i
single {Data.Nat.Base.suc n} zero f h = trans (+-cong refl (trans (sum-cong-≋ (λ u → h (suc u) (λ ()))) (sum-zero n))) (+-identityʳ _)
single (suc i) f h = trans (+-cong (h zero (λ ())) (single i (λ u → f (suc u)) (λ u p → h (suc u) (λ { E.refl → p E.refl })))) (+-identityˡ _)

-- The two axes enumerate finite supports. A grade can be a tuple
-- (total multidegree, first multidegree) or a coarser tag.
module Extract {g} {G : Set g} (eq : ∀ (x y : G) → Relation.Nullary.Dec (x ≡ y))
  {m n} (grade : Fin m → Fin n → G) (a : Fin m → Carrier) (b : Fin n → Carrier) where

  select : G → Fin m → Fin n → Carrier
  select t i j with eq (grade i j) t
  ... | yes _ = a i * b j
  ... | no _ = 0#

  coefficient : G → Carrier
  coefficient t = sum λ i → sum (select t i)

  miss : ∀ t i j → grade i j ≢ t → select t i j ≈ 0#
  miss t i j h with eq (grade i j) t
  ... | no _ = refl
  ... | yes p = Data.Empty.⊥-elim (h p)

  isolate : ∀ i j → (∀ u v → grade u v ≡ grade i j → (u ≡ i) × (v ≡ j)) →
    coefficient (grade i j) ≈ a i * b j
  isolate i j unique = trans (single i (λ u → sum (select t u)) rows)
    (trans (single j (select t i) cells) hit)
    where
    t = grade i j
    rows : ∀ u → u ≢ i → sum (select t u) ≈ 0#
    rows u p = trans (sum-cong-≋ (λ v → miss t u v
      (λ e → p (Data.Product.Base.proj₁ (unique u v e))))) (sum-zero n)
    cells : ∀ v → v ≢ j → select t i v ≈ 0#
    cells v p = miss t i v (λ e → p (Data.Product.Base.proj₂ (unique i v e)))
    hit : select (grade i j) i j ≈ a i * b j
    hit with eq (grade i j) (grade i j)
    ... | yes _ = refl
    ... | no p = Data.Empty.⊥-elim (p E.refl)

-- Tagging the left multidegree suffices in every left-cancellative grading.
module Convolution {g} {G : Set g} (_⊕_ : G → G → G)
  (cancel : ∀ x {y z} → x ⊕ y ≡ x ⊕ z → y ≡ z)
  (eq : ∀ (x y : G × G) → Relation.Nullary.Dec (x ≡ y))
  {m n} (p : Fin m → G) (q : Fin n → G)
  (pinj : ∀ {i j} → p i ≡ p j → i ≡ j)
  (qinj : ∀ {i j} → q i ≡ q j → i ≡ j)
  (a : Fin m → Carrier) (b : Fin n → Carrier) where

  open Extract eq (λ i j → p i ⊕ q j , p i) a b public
  split : ∀ i j → coefficient (p i ⊕ q j , p i) ≈ a i * b j
  split i j = isolate i j unique
    where
    unique : ∀ u v → (p u ⊕ q v , p u) ≡ (p i ⊕ q j , p i) → (u ≡ i) × (v ≡ j)
    unique u v e with pinj {u} {i} (E.cong Data.Product.Base.proj₂ e)
    ... | E.refl = E.refl , qinj (cancel (p i) (E.cong Data.Product.Base.proj₁ e))
