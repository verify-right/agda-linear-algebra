{-# OPTIONS --safe --without-K #-}
-- Relation between the two extended-Euclid developments.
--
-- `Algebra.EuclideanGCD` (agda-polynomial-algebra) assumes a size function
-- with `size b = 0 → b ≈ 0` and division with `size r < size b`, and gives
-- g = s a + t b with g ∣ a, g ∣ b (no decidable equality).
-- `Algebra.EuclideanDomain` assumes decidable `x ≈ 0`, a measure ν and
-- division with `r ≈ 0 ∨ ν r < ν b`, and gives cofactors
-- a = g a₁, b = g b₁, s a₁ + t b₁ = 1 (`Algebra.CoprimePower.GCD`).
--  * `to-sized-gcd`: the certificate gives the conclusion of
--    `Algebra.EuclideanGCD.GCD` for any a, b, so the certificate subsumes it.
--  * `euclidean-from-size`: if the size respects ≈ and size 0 = 0, the
--    hypotheses of `Algebra.EuclideanGCD` give a `Euclidean` structure. The
--    two extra assumptions are what decidable equality needs.
-- Hence the sized interface is the weaker hypothesis on the input and the
-- certificate the stronger conclusion; gcd-cert of `euclidean-from-size`
-- computes the same gcd as `Algebra.EuclideanGCD.gcd` up to association.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ; _<_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Nullary using (Dec; yes; no)
open import Data.Nat.Properties using (_≟_)
module Algebra.EuclideanBridge {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
import Algebra.CoprimePower R as CP
import Algebra.EuclideanDomain R as ED
import Algebra.EuclideanGCD R as EG

to-sized-gcd : ∀ {size size-zero divide} {a b : Carrier} → CP.GCD a b → EG.GCD size size-zero divide a b
to-sized-gcd {a = a} {b} G = record
  { g = CP.GCD.g G ; s = CP.GCD.s G ; t = CP.GCD.t G
  ; bezout = CP.gcd-bezout G ; left = CP.gcd-left G ; right = CP.gcd-right G }

module _ (size : Carrier → ℕ) (size-zero : ∀ b → size b ≡ 0 → b ≈ 0#)
         (divide : ∀ a b → size b ≢ 0 → Σ Carrier λ q → Σ Carrier λ r → (a ≈ q * b + r) × (size r < size b))
         (size-cong : ∀ {x y} → x ≈ y → size x ≡ size y) (size-0 : size 0# ≡ 0) where

  euclidean-from-size : ED.Euclidean
  euclidean-from-size = record
    { ν = size
    ; zero? = zero?
    ; divmod = λ a b b≢0 → conv (divide a b (λ s0 → b≢0 (size-zero b s0)))
    }
    where
    zero? : ∀ x → Dec (x ≈ 0#)
    zero? x with size x ≟ 0
    ... | yes h = yes (size-zero x h)
    ... | no h = no (λ x≈0 → h (P.trans (size-cong x≈0) size-0))
    conv : ∀ {a b} → (Σ Carrier λ q → Σ Carrier λ r → (a ≈ q * b + r) × (size r < size b)) →
           Σ Carrier λ q → Σ Carrier λ r → (a ≈ b * q + r) × ((r ≈ 0#) ⊎ (size r < size b))
    conv (q , r , e , lt) = q , r , trans e (+-congʳ (*-comm q _)) , inj₂ lt
