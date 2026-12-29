{-# OPTIONS --safe --without-K #-}
-- Ideal-wise heights over ℤ[√d] for every integer d.
--
-- `allSys d` is the family of valuation systems of `Arithmetic.QuadraticAllPrimes.val-system` (c = 1, e = d): every prime p,
-- split, inert or ramified, including p = 2 and p² ∣ d. A product of elements with ideal-wise bounds has an ideal-wise
-- bound (`prodI`, in `Arithmetic.HeightLeIdeal`, for any family of systems), and `toK` turns it into the norm-wise
-- `HeightLeK`, which uses only the identity Σ fᵢ·vᵢ(a) = v_p(N a) of each system, that is |N a| = ∏ N𝔭^{v𝔭(a)}.
module Arithmetic.HeightLeAll where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ; +_) renaming (_*_ to _*ᶻ_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; foldr; map)
open import Relation.Binary.PropositionalEquality as P using (refl)
open import Data.Nat.Primality using (Prime)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.HeightLeIdeal
open import Arithmetic.HeightLeQuadratic using (HeightLeK; FamilyK; _*ᴷ_; oneᴷ)
open import Arithmetic.QuadraticAllPrimes using (val-system)

allSys : ∀ d q → Prime (base q) → ValSystem d q
allSys d q pp = val-system q pp d (+ 1) d (P.sym (one-sq d))
  where one-sq : ∀ d → ((+ 1) *ᶻ (+ 1)) *ᶻ d P.≡ d
        one-sq d = ZP.*-identityˡ d

-- Ideal-wise height bound at every prime of ℤ[√d].
HeightLeAll : ∀ d → ℕ → FamilyK d → Set
HeightLeAll d C y = HeightLeI (allSys d) C y

-- Ideal-wise bounds imply the norm bound, for every d.
HeightLeAll⇒K : ∀ {d C} {y : FamilyK d} → HeightLeAll d C y → HeightLeK C y
HeightLeAll⇒K = toK

-- Products: the ideal-wise bounds multiply, and so do the norm bounds they imply.
prodAll : ∀ {d} {I : Set} (xs : List I) (C : I → ℕ) (y : I → FamilyK d) → (∀ i → HeightLeAll d (C i) (y i)) →
  HeightLeK (foldr ℕ._*_ 1 (map C xs)) (λ q → foldr _*ᴷ_ oneᴷ (map (λ i → y i q) xs))
prodAll {d} xs C y X = toK (prodI {Sys = allSys d} xs C y X)
