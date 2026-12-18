{-# OPTIONS --safe --without-K #-}
-- Coprime factors of a power are associated to powers.
--
-- Theorem (`coprime-power`). Let R be a commutative ring with decidable
-- equality to 0, cancellation of nonzero factors, and a gcd certificate for
-- every pair (`GCD`: a = g a₁, c = g c₁, s a₁ + t c₁ = 1). If a, b are
-- coprime (s a + t b = 1) and a·b = cⁿ with n ≥ 1, then
--   a = dⁿ · η   with η a unit, d = gcd(a, c).
-- By symmetry the same holds for b. Zero cases: a = 0 gives d = 0, η = 1.
-- Proof (no unique factorization): with a = g a₁, c = g c₁ and g ≠ 0,
-- a₁ b = gⁿ⁻¹ c₁ⁿ. Since a₁ and c₁ⁿ are coprime, a₁ divides gⁿ⁻¹:
-- gⁿ⁻¹ = a₁ h. Cancelling a₁ gives b = h c₁ⁿ, and h divides aⁿ⁻¹ because
-- aⁿ⁻¹ = gⁿ⁻¹ a₁ⁿ⁻¹ = h a₁ⁿ. As aⁿ⁻¹ and b are coprime, h is a unit, and
-- gⁿ = g a₁ h = a h gives a = gⁿ h⁻¹.
-- Source: constructive form of the lemma used by Mathlib
--   `exists_associated_pow_of_mul_eq_pow` (UFD, Mathlib/Algebra/GCDMonoid/Basic.lean);
--   the gcd argument with g = gcd(a, c) is the classical n = 2 trick
--   (G. H. Hardy and E. M. Wright, An Introduction to the Theory of
--   Numbers, 6th ed., §13.? Pythagorean triples), generalized to n.
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Nullary using (Dec)
import Level
import Data.Nat.Base
module Algebra.CoprimePower {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)

pow : Carrier → ℕ → Carrier
pow x zero = 1#
pow x (suc n) = x * pow x n

Coprime : Carrier → Carrier → Set (c Level.⊔ ℓ)
Coprime a b = Σ Carrier λ s → Σ Carrier λ t → s * a + t * b ≈ 1#

record GCD (a b : Carrier) : Set (c Level.⊔ ℓ) where
  field
    g a₁ b₁ s t : Carrier
    a≈ : a ≈ g * a₁
    b≈ : b ≈ g * b₁
    unit : s * a₁ + t * b₁ ≈ 1#

record Unit (η : Carrier) : Set (c Level.⊔ ℓ) where
  field inv : Carrier
        inv-η : η * inv ≈ 1#

-- A gcd certificate is a gcd in the usual sense: g = s a + t b, g divides
-- a and b, and every common divisor divides g. These are the conclusions of
-- `Algebra.EuclideanGCD.GCD` (agda-polynomial-algebra); the certificate is
-- stronger because s a₁ + t b₁ = 1 holds without cancellation.
module _ {a b : Carrier} (G : GCD a b) where
  private module G = GCD G

  gcd-bezout : G.g ≈ G.s * a + G.t * b
  gcd-bezout = begin
    G.g                           ≈⟨ trans (sym (*-identityʳ _)) (*-congˡ (sym G.unit)) ⟩
    G.g * (G.s * G.a₁ + G.t * G.b₁) ≈⟨ solve 5 (λ g s x t y → g :* (s :* x :+ t :* y) := s :* (g :* x) :+ t :* (g :* y)) refl G.g G.s G.a₁ G.t G.b₁ ⟩
    G.s * (G.g * G.a₁) + G.t * (G.g * G.b₁) ≈⟨ +-cong (*-congˡ (sym G.a≈)) (*-congˡ (sym G.b≈)) ⟩
    G.s * a + G.t * b             ∎

  gcd-left : Σ Carrier λ k → a ≈ k * G.g
  gcd-left = G.a₁ , trans G.a≈ (*-comm _ _)

  gcd-right : Σ Carrier λ k → b ≈ k * G.g
  gcd-right = G.b₁ , trans G.b≈ (*-comm _ _)

  gcd-greatest : ∀ {e} → (Σ Carrier λ k → a ≈ k * e) → (Σ Carrier λ l → b ≈ l * e) → Σ Carrier λ m → G.g ≈ m * e
  gcd-greatest {e} (k , a≈) (l , b≈) = (G.s * k + G.t * l) , trans gcd-bezout
    (trans (+-cong (*-congˡ a≈) (*-congˡ b≈)) (solve 5 (λ s k e t l → s :* (k :* e) :+ t :* (l :* e) := (s :* k :+ t :* l) :* e) refl G.s k e G.t l))

------------------------------------------------------------------------
-- Power calculus

pow-* : ∀ x y n → pow (x * y) n ≈ pow x n * pow y n
pow-* x y zero = sym (*-identityˡ 1#)
pow-* x y (suc n) = trans (*-congˡ (pow-* x y n)) (solve 4 (λ x y p q → (x :* y) :* (p :* q) := (x :* p) :* (y :* q)) refl x y (pow x n) (pow y n))

pow-+ : ∀ x m n → pow x (m Data.Nat.Base.+ n) ≈ pow x m * pow x n
pow-+ x zero n = sym (*-identityˡ _)
pow-+ x (suc m) n = trans (*-congˡ (pow-+ x m n)) (sym (*-assoc _ _ _))

pow-cong : ∀ {x y} n → x ≈ y → pow x n ≈ pow y n
pow-cong zero e = refl
pow-cong (suc n) e = *-cong e (pow-cong n e)

-- Coprimality is closed under products (Bézout identities multiply).
coprime-* : ∀ {x y z} → Coprime x y → Coprime x z → Coprime x (y * z)
coprime-* {x} {y} {z} (s , t , e) (s′ , t′ , e′) =
  (s * (s′ * x + t′ * z) + t * y * s′) , (t * t′) , trans
    (solve 8 (λ x y z s t s′ t′ _ → (s :* (s′ :* x :+ t′ :* z) :+ t :* y :* s′) :* x :+ (t :* t′) :* (y :* z)
        := (s :* x :+ t :* y) :* (s′ :* x :+ t′ :* z)) refl x y z s t s′ t′ 0#)
    (trans (*-cong e e′) (*-identityˡ 1#))

coprime-1 : ∀ x → Coprime x 1#
coprime-1 x = 0# , 1# , trans (+-congˡ (*-identityˡ 1#)) (trans (+-congʳ (zeroˡ x)) (+-identityˡ 1#))

coprime-pow : ∀ {x y} n → Coprime x y → Coprime x (pow y n)
coprime-pow zero _ = coprime-1 _
coprime-pow (suc n) cp = coprime-* cp (coprime-pow n cp)

coprime-sym : ∀ {x y} → Coprime x y → Coprime y x
coprime-sym (s , t , e) = t , s , trans (+-comm _ _) e

coprime-pow-left : ∀ {x y} n → Coprime x y → Coprime (pow x n) y
coprime-pow-left n cp = coprime-sym (coprime-pow n (coprime-sym cp))

------------------------------------------------------------------------
-- The theorem

module _ (zero? : ∀ x → Dec (x ≈ 0#))
         (cancel : ∀ {g x y} → ¬ g ≈ 0# → g * x ≈ g * y → x ≈ y)
         (gcd : ∀ a b → GCD a b) where

  coprime-power : ∀ a b c n → Coprime a b → a * b ≈ pow c (suc n) →
    Σ Carrier λ d → Σ Carrier λ η → Unit η × (a ≈ pow d (suc n) * η)
  coprime-power a b c n cop ab≈ with zero? a
  ... | yes a≈0 = 0# , 1# , record { inv = 1# ; inv-η = *-identityˡ 1# } ,
    trans a≈0 (sym (trans (*-identityʳ _) (trans (*-congʳ (refl {0#})) (zeroˡ _))))
  ... | no a≢0 with zero? (GCD.g G)
    where G = gcd a c
  ... | yes g≈0 = ⊥-elim (a≢0 (trans (GCD.a≈ (gcd a c)) (trans (*-congʳ g≈0) (zeroˡ _))))
    where open import Data.Empty using (⊥-elim)
  ... | no g≢0 = go
    where
    G = gcd a c
    open GCD G
    C = pow b₁ (suc n)
    a₁≢0 : ¬ a₁ ≈ 0#
    a₁≢0 a₁0 = a≢0 (trans a≈ (trans (*-congˡ a₁0) (zeroʳ _)))
    -- g · (a₁ b) = g · (gⁿ b₁ⁿ⁺¹)
    step1 : a₁ * b ≈ pow g n * C
    step1 = cancel g≢0 (begin
      g * (a₁ * b)           ≈⟨ sym (*-assoc _ _ _) ⟩
      (g * a₁) * b           ≈⟨ *-congʳ (sym a≈) ⟩
      a * b                  ≈⟨ ab≈ ⟩
      pow c (suc n)          ≈⟨ pow-cong (suc n) b₁≈′ ⟩
      pow (g * b₁) (suc n)   ≈⟨ pow-* g b₁ (suc n) ⟩
      pow g (suc n) * C      ≈⟨ sym (*-assoc _ _ _) ⟨
      g * (pow g n * C)      ∎)
      where b₁≈′ : c ≈ g * b₁
            b₁≈′ = b≈
    s″ = proj₁ (coprime-pow {a₁} {b₁} (suc n) (s , t , unit))
    t″ = proj₁ (proj₂ (coprime-pow {a₁} {b₁} (suc n) (s , t , unit)))
    e″ = proj₂ (proj₂ (coprime-pow {a₁} {b₁} (suc n) (s , t , unit)))
    h = pow g n * s″ + t″ * b
    g-n : pow g n ≈ a₁ * h
    g-n = begin
      pow g n                                         ≈⟨ trans (sym (*-identityʳ _)) (*-congˡ (sym e″)) ⟩
      pow g n * (s″ * a₁ + t″ * C)                    ≈⟨ solve 5 (λ gn s a₁ t C → gn :* (s :* a₁ :+ t :* C) := a₁ :* (gn :* s) :+ t :* (gn :* C)) refl (pow g n) s″ a₁ t″ C ⟩
      a₁ * (pow g n * s″) + t″ * (pow g n * C)        ≈⟨ +-congˡ (*-congˡ (sym step1)) ⟩
      a₁ * (pow g n * s″) + t″ * (a₁ * b)             ≈⟨ solve 5 (λ a₁ gn s t b → a₁ :* (gn :* s) :+ t :* (a₁ :* b) := a₁ :* (gn :* s :+ t :* b)) refl a₁ (pow g n) s″ t″ b ⟩
      a₁ * h ∎
    b≈h : b ≈ h * C
    b≈h = cancel a₁≢0 (trans step1 (trans (*-congʳ g-n) (*-assoc _ _ _)))
    -- aⁿ = h · a₁ⁿ⁺¹
    a-n : pow a n ≈ h * pow a₁ (suc n)
    a-n = trans (pow-cong n a≈) (trans (pow-* g a₁ n) (trans (*-congʳ g-n) (solve 3 (λ a₁ h p → (a₁ :* h) :* p := h :* (a₁ :* p)) refl a₁ h (pow a₁ n))))
    inv-data = coprime-pow-left n cop
    s₂ = proj₁ inv-data
    t₂ = proj₁ (proj₂ inv-data)
    e₂ = proj₂ (proj₂ inv-data)
    η : Carrier
    η = s₂ * pow a₁ (suc n) + t₂ * C
    h-η : h * η ≈ 1#
    h-η = begin
      h * η                                           ≈⟨ solve 5 (λ h s p t C → h :* (s :* p :+ t :* C) := s :* (h :* p) :+ t :* (h :* C)) refl h s₂ (pow a₁ (suc n)) t₂ C ⟩
      s₂ * (h * pow a₁ (suc n)) + t₂ * (h * C)        ≈⟨ +-cong (*-congˡ (sym a-n)) (*-congˡ (sym b≈h)) ⟩
      s₂ * pow a n + t₂ * b                           ≈⟨ e₂ ⟩
      1# ∎
    a-eq : a ≈ pow g (suc n) * η
    a-eq = begin
      a                          ≈⟨ trans (sym (*-identityʳ _)) (*-congˡ (sym h-η)) ⟩
      a * (h * η)                ≈⟨ sym (*-assoc _ _ _) ⟩
      (a * h) * η                ≈⟨ *-congʳ a-h ⟩
      pow g (suc n) * η ∎
      where
      a-h : a * h ≈ pow g (suc n)
      a-h = begin
        a * h                    ≈⟨ *-congʳ a≈ ⟩
        (g * a₁) * h             ≈⟨ *-assoc _ _ _ ⟩
        g * (a₁ * h)             ≈⟨ *-congˡ (sym g-n) ⟩
        g * pow g n              ∎

    go : Σ Carrier λ d → Σ Carrier λ η′ → Unit η′ × (a ≈ pow d (suc n) * η′)
    go = g , η , record { inv = h ; inv-η = trans (*-comm _ _) h-η } , a-eq
