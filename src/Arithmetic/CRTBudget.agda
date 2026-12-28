{-# OPTIONS --safe --without-K #-}
-- Resource certificates for Chinese-remainder reconstruction.
--
-- Let m₁,…,mₖ be moduli with product M = ∏ mᵢ, and let the reconstruction be the usual sum
--     z = Σᵢ rᵢ · cᵢ · yᵢ,
-- where rᵢ is a residue (∣rᵢ∣ ≤ B), cᵢ = M / mᵢ is a cofactor (∣cᵢ∣ ≤ M) and yᵢ is the inverse of cᵢ
-- modulo mᵢ (∣yᵢ∣ ≤ B). Two different sizes have to be kept apart:
--   * the canonical result is a residue modulo M, so its height is at most M (`canonical-bound`);
--   * the sum actually computed, before reduction, is only bounded by k·B²·M (`recon-bound`).
-- The gap between them is the explicit factor k·B² (`budget-gap`): reconstruction is cheap in the size of
-- its answer and expensive in the size of its intermediates. That separation is the content of this
-- module; it is a statement about sizes, not about the correctness of CRT, which is not proved here
-- (`Algebra.LinearCRT` proves the gluing itself, without sizes).
-- The bounds are consequences of the composition laws in `Arithmetic.HeightCalculus`; nothing here
-- assumes that resources combine additively.
-- Reference: Bach–Shallit, Algorithmic Number Theory, §5.6 (CRT reconstruction and its cost).
module Arithmetic.CRTBudget where

open import Data.List.Base using (List; []; _∷_; length; foldr; map)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; z≤n; s≤s) renaming (_≤_ to _≤ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; ∣_∣) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.HeightCalculus using (Bound; bound-+; bound-*; bound-mono)

-- The product of the moduli.
prod : List ℕ → ℕ
prod [] = 1
prod (m ∷ ms) = m * prod ms

-- One summand of the reconstruction: residue, cofactor, multiplier.
Term : Set
Term = ℤ × ℤ × ℤ

value : Term → ℤ
value (r , c , y) = r *ᶻ (c *ᶻ y)

recon : List Term → ℤ
recon [] = + 0
recon (t ∷ ts) = value t +ᶻ recon ts

-- Each term is bounded by B · M · B.
term-bound : ∀ B M (t : Term) → Bound B (proj₁ t) → Bound M (proj₁ (proj₂ t)) → Bound B (proj₂ (proj₂ t)) →
             Bound (B * (M * B)) (value t)
term-bound B M (r , c , y) hr hc hy = bound-* r (c *ᶻ y) hr (bound-* c y hc hy)

-- The computed sum: k terms, so k · B² · M.
recon-bound : ∀ B M ts →
              (∀ (t : Term) → Bound B (proj₁ t)) → (∀ (t : Term) → Bound M (proj₁ (proj₂ t))) → (∀ (t : Term) → Bound B (proj₂ (proj₂ t))) →
              Bound (length ts * (B * (M * B))) (recon ts)
recon-bound B M [] _ _ _ = z≤n
recon-bound B M (t ∷ ts) hr hc hy =
  bound-+ (value t) (recon ts) (term-bound B M t (hr t) (hc t) (hy t)) (recon-bound B M ts hr hc hy)

-- The canonical answer is a residue modulo M.
canonical-bound : ∀ M z → ∣ z ∣ ≤ₙ M → Bound M z
canonical-bound M z h = h

-- The intermediate certificate exceeds the answer's by the factor k · B², which is explicit.
budget-gap : ∀ B M k → 1 ≤ₙ B → 1 ≤ₙ k → M ≤ₙ k * (B * (M * B))
budget-gap B M k 1≤B 1≤k = NP.≤-trans inner (NP.*-mono-≤ 1≤k NP.≤-refl)
  where
  M≤MB : M ≤ₙ M * B
  M≤MB = NP.≤-trans (NP.≤-reflexive (PE.sym (NP.*-identityʳ M))) (NP.*-monoʳ-≤ M 1≤B)
  inner : M ≤ₙ 1 * (B * (M * B))
  inner = NP.≤-trans M≤MB
            (NP.≤-trans (NP.≤-reflexive (PE.sym (NP.*-identityˡ (M * B))))
              (NP.≤-trans (NP.*-monoˡ-≤ (M * B) 1≤B) (NP.≤-reflexive (PE.sym (NP.*-identityˡ (B * (M * B)))))))
