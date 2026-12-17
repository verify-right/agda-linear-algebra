{-# OPTIONS --safe --without-K #-}
module Asymptotic.Example where

open import Asymptotic.Selection
import Data.Empty
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; m≤m+n; m≤n+m; n≤1+n; *-identityʳ; ≤-reflexive)
open import Data.Product.Base using (_,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

-- A nonempty batch incurs one setup charge.
Batch : ℕ → ℕ → Set
Batch n b = n ≢ 0 → 1 ≤ b

join : ∀ {n m b c} → Batch n b → Batch m c → Batch (n + m) (b + c)
join {zero} {m} {b} {c} f g h = ≤-trans (g h) (m≤n+m c b)
join {suc n} {m} {b} {c} f g h = ≤-trans (f (λ ())) (m≤m+n b c)

blocks : Good Batch
blocks q = suc q , 1 , s≤s z≤n , ≤-trans (≤-reflexive (*-identityʳ q)) (n≤1+n q) , λ _ → s≤s z≤n

open Schedule (Select.select Batch (λ h → Data.Empty.⊥-elim (h refl)) join {1} (λ _ → s≤s z≤n) blocks)
empty : cost 0 ≡ 0
empty = refl

packed : cost 4 ≡ 1
packed = refl

threshold : proj₁ (modulus 2) ≡ 20
threshold = refl
