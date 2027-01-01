{-# OPTIONS --safe --without-K #-}
-- Euclid's algorithm for a family of periods closed under subtraction.
--
-- Let P : ℕ → Set be a predicate ("k is a period") such that, for a ≤ b, P a and P b imply
-- P (b ∸ a). Then for 1 ≤ a with P a and P b there is k with P k, k ∣ a and k ∣ b.
-- Proof by induction on a bound s ≥ a + b. If b = 0, take k = a. If a ≤ b, apply the induction
-- hypothesis to (a, b ∸ a); if b ≤ a, apply it to (b, a ∸ b). The sum decreases at each step.
-- For Frobenius powers, P k says "every y in a set is fixed by y ↦ y^(q^k)".
-- No decidability is used.
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _+_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility using (_∣_; divides; ∣m∣n⇒∣m+n)
open import Data.Product.Base using (∃; _×_; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst; sym; trans)

module LinearAlgebra.PeriodEuclid (P : ℕ → Set)
  (P-sub : ∀ {a b} → a ≤ b → P a → P b → P (b ∸ a)) where

drop-suc : ∀ {m n : ℕ} → suc m ≤ suc n → m ≤ n
drop-suc (s≤s p) = p

euclid : ∀ (s a b : ℕ) → a + b ≤ s → 1 ≤ a → P a → P b → ∃ λ k → P k × (k ∣ a) × (k ∣ b)
euclid zero zero _ _ () _ _
euclid zero (suc _) _ () _ _ _
euclid (suc s) a zero _ _ Pa _ = a , Pa , divides 1 (sym (ℕP.+-identityʳ a)) , divides 0 refl
euclid (suc s) zero (suc b) _ () _ _
euclid (suc s) (suc a) (suc b) sum _ Pa Pb with ℕP.≤-total (suc a) (suc b)
... | inj₁ a≤b =
  let c = suc b ∸ suc a
      cs = ℕP.m+[n∸m]≡n a≤b
      bound : suc b ≤ s
      bound = ℕP.≤-trans (ℕP.m≤m+n (suc b) a)
        (drop-suc (subst (λ t → t ≤ suc s) (trans (ℕP.+-comm (suc a) (suc b)) (ℕP.+-suc (suc b) a)) sum))
      sum' : suc a + c ≤ s
      sum' = subst (λ t → t ≤ s) (sym cs) bound
      (k , Pk , ka , kc) = euclid s (suc a) c sum' (s≤s z≤n) Pa (P-sub a≤b Pa Pb)
  in k , Pk , ka , subst (λ t → k ∣ t) cs (∣m∣n⇒∣m+n ka kc)
... | inj₂ b≤a =
  let c = suc a ∸ suc b
      cs = ℕP.m+[n∸m]≡n b≤a
      bound : suc a ≤ s
      bound = ℕP.≤-trans (ℕP.m≤m+n (suc a) b)
        (drop-suc (subst (λ t → t ≤ suc s) (ℕP.+-suc (suc a) b) sum))
      sum' : suc b + c ≤ s
      sum' = subst (λ t → t ≤ s) (sym cs) bound
      (k , Pk , kb , kc) = euclid s (suc b) c sum' (s≤s z≤n) Pb (P-sub b≤a Pb Pa)
  in k , Pk , subst (λ t → k ∣ t) cs (∣m∣n⇒∣m+n kb kc) , kb
