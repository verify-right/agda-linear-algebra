{-# OPTIONS --safe --without-K #-}
-- Extended Euclidean algorithm over an effective Euclidean domain.
--
-- Data: a commutative ring R, a measure ν : R → ℕ, decidable equality to 0
-- and division with remainder  a = b·q + r,  r = 0 or ν r < ν b  (b ≠ 0).
-- `gcd-cert a b` returns the cofactor certificate of
-- `Algebra.CoprimePower.GCD`: g, a₁, b₁, s, t with a = g a₁, b = g b₁ and
-- s a₁ + t b₁ = 1; hence g = s a + t b and every common divisor divides g.
-- Recursion is on the fuel ν b + 1, which decreases because ν r < ν b.
-- Step: from gcd(b, r) = (g, b₁′, r₁′, s′, t′) put a₁ = b₁′ q + r₁′,
-- b₁ = b₁′, s = t′, t = s′ − t′ q.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Chapter II, §5 (Euclidean
--   rings are principal); constructive extended Euclid as in
--   Knuth, TAOCP vol. 2, §4.5.2, Algorithm X.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.EuclideanDomain {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
import Level
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; s≤s)
import Data.Nat.Properties as NP
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Algebra.CoprimePower R using (GCD)

record Euclidean : Set (c Level.⊔ ℓ) where
  field
    ν : Carrier → ℕ
    zero? : ∀ x → Dec (x ≈ 0#)
    divmod : ∀ a b → ¬ b ≈ 0# → Σ Carrier λ q → Σ Carrier λ r → (a ≈ b * q + r) × ((r ≈ 0#) ⊎ (ν r < ν b))

module _ (E : Euclidean) where
  open Euclidean E
  open import Data.Integer.Base using (+_)
  open import Data.Empty using (⊥-elim)

  gcd-fuel : ∀ k a b → ν b < k → GCD a b
  gcd-fuel zero a b ()
  gcd-fuel (suc k) a b νb<k with zero? b
  ... | yes b≈0 = record { g = a ; a₁ = 1# ; b₁ = 0# ; s = 1# ; t = 0#
                        ; a≈ = sym (*-identityʳ a) ; b≈ = trans b≈0 (sym (zeroʳ a))
                        ; unit = solve 0 (con (+ 1) :* con (+ 1) :+ con (+ 0) :* con (+ 0) := con (+ 1)) refl }
  ... | no b≢0 with divmod a b b≢0
  ... | q , r , a≈ , inj₁ r≈0 = record { g = b ; a₁ = q ; b₁ = 1# ; s = 0# ; t = 1#
                        ; a≈ = trans a≈ (trans (+-congˡ r≈0) (+-identityʳ _))
                        ; b≈ = sym (*-identityʳ b)
                        ; unit = trans (+-cong (zeroˡ q) (*-identityˡ 1#)) (+-identityˡ 1#) }
  ... | q , r , a≈ , inj₂ νr<νb = step (gcd-fuel k b r (NP.<-≤-trans νr<νb (NP.≤-pred νb<k)))
    where
    step : GCD b r → GCD a b
    step G = record { g = G.g ; a₁ = G.a₁ * q + G.b₁ ; b₁ = G.a₁ ; s = G.t ; t = G.s + - (G.t * q)
                    ; a≈ = trans a≈ (trans (+-cong (*-congʳ G.a≈) G.b≈)
                        (solve 5 (λ g x q y z → (g :* x) :* q :+ g :* y := g :* (x :* q :+ y)) refl G.g G.a₁ q G.b₁ G.b₁))
                    ; b≈ = G.a≈
                    ; unit = trans (solve 5 (λ s t q x y → t :* (x :* q :+ y) :+ (s :+ :- (t :* q)) :* x := s :* x :+ t :* y) refl G.s G.t q G.a₁ G.b₁) G.unit }
      where module G = GCD G

  gcd-cert : ∀ a b → GCD a b
  gcd-cert a b = gcd-fuel (suc (ν b)) a b (NP.n<1+n (ν b))
