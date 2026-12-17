{-# OPTIONS --safe --without-K #-}
-- A modulus at precision q guarantees q f(n) ≤ n beyond the threshold.
module Asymptotic.Rate where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _⊔_; z≤n; s≤s)
open import Data.Nat.Properties
import Relation.Nullary
import Data.Sum.Base
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (sym; trans; cong)

Small : (ℕ → ℕ) → Set
Small f = ∀ q → ∃ λ N → ∀ n → N ≤ n → q * f n ≤ n

half : ∀ {q a b n} → (q + q) * a ≤ n → (q + q) * b ≤ n → q * (a + b) ≤ n
half {q} {a} {b} {n} x y = *-cancelˡ-≤ 2
  (≤-trans (≤-reflexive (trans (sym (*-assoc 2 q (a + b)))
    (trans (cong (_* (a + b)) (cong (q +_) (+-identityʳ q))) (*-distribˡ-+ (q + q) a b))))
    (≤-trans (+-mono-≤ x y) (+-mono-≤ ≤-refl (m≤m+n n 0))))

zero-rate : Small (λ _ → 0)
zero-rate q = 0 , λ n _ → ≤-trans (≤-reflexive (*-zeroʳ q)) z≤n

plus : ∀ {f g} → Small f → Small g → Small (λ n → f n + g n)
plus {f} {g} hf hg q with hf (q + q) | hg (q + q)
... | i , a | j , b = i ⊔ j , λ n h → half {q} {f n} {g n}
  (a n (≤-trans (m≤m⊔n i j) h)) (b n (≤-trans (m≤n⊔m i j) h))

peak : (ℕ → ℕ) → ℕ → ℕ
peak f zero = f 0
peak f (suc n) = peak f n ⊔ f (suc n)

covers : ∀ f {i n} → i ≤ n → f i ≤ peak f n
covers f {zero} {zero} _ = ≤-refl
covers f {i} {suc n} h with i ≤? n
... | Relation.Nullary.yes p = ≤-trans (covers f p) (m≤m⊔n _ _)
... | Relation.Nullary.no p rewrite ≤-antisym h (≰⇒> p) = m≤n⊔m _ _

private
  upper : ∀ f q n k → (∀ i → i ≤ k → q * f i ≤ n) → q * peak f k ≤ n
  upper f q n zero h = h 0 ≤-refl
  upper f q n (suc k) h = ≤-trans (≤-reflexive (*-distribˡ-⊔ q (peak f k) (f (suc k))))
    (⊔-lub (upper f q n k (λ i e → h i (m≤n⇒m≤1+n e))) (h _ ≤-refl))

peak-small : ∀ {f} → Small f → Small (peak f)
peak-small {f} h q with h q
... | k , e = q * peak f k , λ n p → upper f q n n (bound n p)
  where
  bound : ∀ n → q * peak f k ≤ n → ∀ i → i ≤ n → q * f i ≤ n
  bound n p i le with ≤-total i k
  ... | Data.Sum.Base.inj₁ lt = ≤-trans (*-monoʳ-≤ q (covers f lt)) p
  ... | Data.Sum.Base.inj₂ ge = ≤-trans (e i ge) le
