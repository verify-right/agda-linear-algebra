{-# OPTIONS --safe --without-K #-}
-- Finite sums Σ_{i<n} f i over a commutative ring: additivity, scaling, exchange of summation order, and the split
-- of a double sum of a function vanishing on the diagonal into the pairs r < s.
--   Σ_r Σ_s f r s = Σ_r Σ_s [r < s] (f r s + f s r)     when f r r = 0     (`split-pairs`).
-- Proof: off the diagonal f r s = [r<s] f r s + [s<r] f r s; exchanging the two sums turns the second part into
-- Σ_r Σ_s [r<s] f s r.
open import Algebra.Bundles using (CommutativeRing)
module Finite.SumRing {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
open import Data.Fin.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
import Data.Fin.Properties as FP
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; ∑-comm; ∑-distrib-+; *-distribˡ-sum; *-distribʳ-sum)
open import Relation.Binary.Reasoning.Setoid setoid
open import Data.Product.Base using (_,_)

private
  _≗≈_ : ∀ {n} → (Fin n → Carrier) → (Fin n → Carrier) → Set _
  f ≗≈ g = ∀ i → f i ≈ g i

sum-cong : ∀ {n} {f g : Fin n → Carrier} → f ≗≈ g → sum f ≈ sum g
sum-cong = sum-cong-≋

-- Additivity, exchange of order and scaling are those of the standard library.
sum-add : ∀ {n} (f g : Fin n → Carrier) → sum (λ i → f i + g i) ≈ sum f + sum g
sum-add = ∑-distrib-+

sum-swap : ∀ {m n} (f : Fin m → Fin n → Carrier) → sum (λ i → sum (λ j → f i j)) ≈ sum (λ j → sum (λ i → f i j))
sum-swap = ∑-comm

sum-scale : ∀ {n} (c : Carrier) (f : Fin n → Carrier) → c * sum f ≈ sum (λ i → c * f i)
sum-scale = *-distribˡ-sum

sum-scaleʳ : ∀ {n} (f : Fin n → Carrier) (c : Carrier) → sum f * c ≈ sum (λ i → f i * c)
sum-scaleʳ f c = *-distribʳ-sum c f

------------------------------------------------------------------------
-- Pairs r < s.

-- c if r < s, else 0.
wt : ∀ {n} → Fin n → Fin n → Carrier → Carrier
wt r s c with toℕ r NP.<? toℕ s
... | yes _ = c
... | no _ = 0#

wt-add : ∀ {n} (r s : Fin n) a b → wt r s (a + b) ≈ wt r s a + wt r s b
wt-add r s a b with toℕ r NP.<? toℕ s
... | yes _ = refl
... | no _ = sym (+-identityˡ 0#)

wt-yes : ∀ {n} (r s : Fin n) c → toℕ r ℕ.< toℕ s → wt r s c ≈ c
wt-yes r s c lt with toℕ r NP.<? toℕ s
... | yes _ = refl
... | no ¬lt = ⊥-elim (¬lt lt)

wt-no : ∀ {n} (r s : Fin n) c → ¬ (toℕ r ℕ.< toℕ s) → wt r s c ≈ 0#
wt-no r s c ¬lt with toℕ r NP.<? toℕ s
... | yes lt = ⊥-elim (¬lt lt)
... | no _ = refl

-- f r s = [r<s] f r s + [s<r] f r s when f r r = 0.
split-entry : ∀ {n} (f : Fin n → Fin n → Carrier) → (∀ r → f r r ≈ 0#) → ∀ r s → f r s ≈ wt r s (f r s) + wt s r (f r s)
split-entry f d r s with NP.<-cmp (toℕ r) (toℕ s)
... | tri< r<s _ _ = sym (trans (+-cong (wt-yes r s _ r<s) (wt-no s r _ (NP.<-asym r<s))) (+-identityʳ _))
... | tri> _ _ s<r = sym (trans (+-cong (wt-no r s _ (NP.<-asym s<r)) (wt-yes s r _ s<r)) (+-identityˡ _))
... | tri≈ _ e _ with FP.toℕ-injective e
... | ≡.refl = trans (d r) (sym (trans (+-cong (wt-no r r _ (NP.<-irrefl ≡.refl)) (wt-no r r _ (NP.<-irrefl ≡.refl))) (+-identityˡ 0#)))

-- Σ_r Σ_s f r s = Σ_r Σ_s [r<s] (f r s + f s r) when f vanishes on the diagonal.
split-pairs : ∀ {n} (f : Fin n → Fin n → Carrier) → (∀ r → f r r ≈ 0#) →
  sum (λ r → sum (λ s → f r s)) ≈ sum (λ r → sum (λ s → wt r s (f r s + f s r)))
split-pairs {n} f d = begin
  sum (λ r → sum (λ s → f r s))
    ≈⟨ sum-cong (λ r → sum-cong (split-entry f d r)) ⟩
  sum (λ r → sum (λ s → wt r s (f r s) + wt s r (f r s)))
    ≈⟨ sum-cong (λ r → sum-add (λ s → wt r s (f r s)) (λ s → wt s r (f r s))) ⟩
  sum (λ r → sum (λ s → wt r s (f r s)) + sum (λ s → wt s r (f r s)))
    ≈⟨ sum-add (λ r → sum (λ s → wt r s (f r s))) (λ r → sum (λ s → wt s r (f r s))) ⟩
  sum (λ r → sum (λ s → wt r s (f r s))) + sum (λ r → sum (λ s → wt s r (f r s)))
    ≈⟨ +-cong refl (sum-swap (λ r s → wt s r (f r s))) ⟩
  sum (λ r → sum (λ s → wt r s (f r s))) + sum (λ s → sum (λ r → wt s r (f r s)))
    ≈⟨ sym (sum-add (λ r → sum (λ s → wt r s (f r s))) (λ r → sum (λ s → wt r s (f s r)))) ⟩
  sum (λ r → sum (λ s → wt r s (f r s)) + sum (λ s → wt r s (f s r)))
    ≈⟨ sum-cong (λ r → sym (sum-add (λ s → wt r s (f r s)) (λ s → wt r s (f s r)))) ⟩
  sum (λ r → sum (λ s → wt r s (f r s) + wt r s (f s r)))
    ≈⟨ sum-cong (λ r → sum-cong (λ s → sym (wt-add r s (f r s) (f s r)))) ⟩
  sum (λ r → sum (λ s → wt r s (f r s + f s r))) ∎

-- (Σ_r f r)(Σ_s g s) = Σ_r Σ_s f r g s.
sum-mul : ∀ {m n} (f : Fin m → Carrier) (g : Fin n → Carrier) →
  sum f * sum g ≈ sum (λ r → sum (λ s → f r * g s))
sum-mul f g = trans (sum-scaleʳ f (sum g)) (sum-cong (λ r → sum-scale (f r) g))
