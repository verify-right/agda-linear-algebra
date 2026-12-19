{-# OPTIONS --safe --without-K #-}
-- A sum of finite types is finite: Σ (i : Fin m). Fin (f i) ↔ Fin (f 0 + … + f (m−1)).
-- `flatten` lists the pairs block by block; `unflatten` is its inverse, by `splitAt` on the first block.
module Fin.SigmaSum where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ; join-splitAt)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
import Data.Sum.Base as Sum
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; trans)

total : ∀ m → (Fin m → ℕ) → ℕ
total zero f = 0
total (suc m) f = f Fin.zero + total m (λ i → f (Fin.suc i))

flatten : ∀ {m} (f : Fin m → ℕ) → Σ (Fin m) (λ i → Fin (f i)) → Fin (total m f)
flatten {suc m} f (Fin.zero , k) = k ↑ˡ total m (λ i → f (Fin.suc i))
flatten {suc m} f (Fin.suc i , k) = f Fin.zero ↑ʳ flatten (λ i → f (Fin.suc i)) (i , k)

unflatten : ∀ {m} (f : Fin m → ℕ) → Fin (total m f) → Σ (Fin m) (λ i → Fin (f i))
unflatten {suc m} f x with splitAt (f Fin.zero) x
... | inj₁ k = Fin.zero , k
... | inj₂ y with unflatten (λ i → f (Fin.suc i)) y
...   | i , k = Fin.suc i , k

unflatten-flatten : ∀ {m} (f : Fin m → ℕ) p → unflatten f (flatten f p) ≡ p
unflatten-flatten {suc m} f (Fin.zero , k) rewrite splitAt-↑ˡ (f Fin.zero) k (total m (λ i → f (Fin.suc i))) = refl
unflatten-flatten {suc m} f (Fin.suc i , k) rewrite splitAt-↑ʳ (f Fin.zero) (total m (λ i → f (Fin.suc i))) (flatten (λ i → f (Fin.suc i)) (i , k))
  | unflatten-flatten (λ i → f (Fin.suc i)) (i , k) = refl

flatten-unflatten : ∀ {m} (f : Fin m → ℕ) x → flatten f (unflatten f x) ≡ x
flatten-unflatten {suc m} f x with splitAt (f Fin.zero) x in eq
... | inj₁ k = trans (cong (λ s → [ _↑ˡ total m (λ i → f (Fin.suc i)) , f Fin.zero ↑ʳ_ ]′ s) (sym eq)) (join-splitAt (f Fin.zero) _ x)
... | inj₂ y with unflatten (λ i → f (Fin.suc i)) y in eq′
...   | i , k = trans (cong (f Fin.zero ↑ʳ_) (trans (cong (flatten (λ i → f (Fin.suc i))) (sym eq′)) (flatten-unflatten (λ i → f (Fin.suc i)) y)))
                  (trans (cong (λ s → [ _↑ˡ total m (λ i → f (Fin.suc i)) , f Fin.zero ↑ʳ_ ]′ s) (sym eq)) (join-splitAt (f Fin.zero) _ x))

total-cong : ∀ m {f g : Fin m → ℕ} → (∀ i → f i ≡ g i) → total m f ≡ total m g
total-cong zero e = refl
total-cong (suc m) e = cong₂ _+_ (e Fin.zero) (total-cong m (λ i → e (Fin.suc i)))
