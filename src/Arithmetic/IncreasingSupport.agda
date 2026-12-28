{-# OPTIONS --safe --without-K #-}
-- Strictly increasing words are determined by their set of letters.
-- For K : Vec (Fin n) j, `supp K ∈ {0,1}ⁿ` marks the letters of K (`Polynomial.SquarefreeCoefficient.supp`).
--   `increasing-distinct`  an increasing word has pairwise distinct letters (`Distinct`);
--   `supp-injective`       two increasing words of the same length with the same support are equal.
-- Hence the squarefree monomials x^K, K increasing, are pairwise distinct (`Polynomial.SquarefreeCoefficient`).
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.IncreasingSupport {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; suc; _<_; _≤_)
open import Data.Nat.Properties as NP using (≤-trans; <-irrefl; <⇒≤; <-cmp)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (toℕ-injective)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup; _[_]≔_)
open import Data.Vec.Properties using (lookup∘update)
open import Data.Vec.Membership.Propositional using (_∈_; _∉_)
open import Data.Vec.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Matrix.Determinant.Sign R using (Increasing)
open import Polynomial.SquarefreeCoefficient R using (supp; Distinct; supp-∉; unset)

private variable n j : ℕ

-- Every letter of an increasing word is at least ℓ.
increasing-lower : ∀ {ℓ′} (K : Vec (Fin n) j) → Increasing ℓ′ K → ∀ {x} → x ∈ K → ℓ′ ≤ toℕ x
increasing-lower (a ∷ K) (ℓ≤a , inc) (here e) = P.subst (λ y → _ ≤ toℕ y) (P.sym e) ℓ≤a
increasing-lower (a ∷ K) (ℓ≤a , inc) (there m) = ≤-trans ℓ≤a (<⇒≤ (increasing-lower K inc m))

-- Every letter of a nonempty increasing word is at least its first letter.
increasing-head-min : ∀ {ℓ′ a} (K : Vec (Fin n) j) → Increasing ℓ′ (a ∷ K) → ∀ {x} → x ∈ a ∷ K → toℕ a ≤ toℕ x
increasing-head-min {a = a} K (_ , inc) (here e) = P.subst (λ y → toℕ a ≤ toℕ y) (P.sym e) NP.≤-refl
increasing-head-min K (_ , inc) (there m) = <⇒≤ (increasing-lower K inc m)

increasing-distinct : ∀ {ℓ′} (K : Vec (Fin n) j) → Increasing ℓ′ K → Distinct K
increasing-distinct [] _ = _
increasing-distinct (a ∷ K) (ℓ≤a , inc) = (λ m → <-irrefl P.refl (increasing-lower K inc m)) , increasing-distinct K inc

private
  -- A letter below the first letter of an increasing word does not occur in it.
  below : ∀ {ℓ′ a} (K : Vec (Fin n) j) (x : Fin n) → Increasing ℓ′ (a ∷ K) → toℕ x < toℕ a → x ∉ a ∷ K
  below K x inc lt m = <-irrefl P.refl (≤-trans lt (increasing-head-min K inc m))

  -- The first letters agree (one direction).
  head-≮ : ∀ {ℓ′ a a′} (K K′ : Vec (Fin n) j) → Increasing ℓ′ (a ∷ K) → Increasing ℓ′ (a′ ∷ K′) →
    supp (a ∷ K) ≡ supp (a′ ∷ K′) → toℕ a < toℕ a′ → ⊥
  head-≮ {a = a} {a′} K K′ inc inc′ e lt = no-way (P.trans (P.sym (lookup∘update a (supp K) true))
    (P.trans (P.cong (λ v → lookup v a) e) (supp-∉ a (a′ ∷ K′) (below K′ a inc′ lt))))
    where
    no-way : true ≡ false → ⊥
    no-way ()

supp-injective : ∀ {ℓ′} (K K′ : Vec (Fin n) j) → Increasing ℓ′ K → Increasing ℓ′ K′ → supp K ≡ supp K′ → K ≡ K′
supp-injective [] [] _ _ _ = P.refl
supp-injective {ℓ′ = ℓ′} (a ∷ K) (a′ ∷ K′) inc inc′ e with <-cmp (toℕ a) (toℕ a′)
... | tri< lt _ _ = ⊥-elim (head-≮ K K′ inc inc′ e lt)
... | tri> _ _ gt = ⊥-elim (head-≮ K′ K inc′ inc (P.sym e) gt)
... | tri≈ _ eq _ with toℕ-injective eq
...   | P.refl = P.cong (a ∷_) (supp-injective K K′ (proj₂ inc) (proj₂ inc′) tails)
  where
  tails : supp K ≡ supp K′
  tails = P.trans (P.sym (unset (supp K) a (supp-∉ a K (proj₁ (increasing-distinct (a ∷ K) inc)))))
            (P.trans (P.cong (λ v → v [ a ]≔ false) e) (unset (supp K′) a (supp-∉ a K′ (proj₁ (increasing-distinct (a ∷ K′) inc′)))))
