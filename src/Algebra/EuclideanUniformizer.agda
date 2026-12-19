{-# OPTIONS --safe --without-K #-}
-- Every irreducible element of an effective Euclidean domain is a uniformizer.
--
-- Given a Euclidean domain with the measure axioms of
-- `Algebra.EuclideanMeasure`, no zero divisors, and an irreducible element π
-- (nonzero, not a unit, and any factorization π = a·b has a or b a unit):
--   * π is prime: from the Bézout certificate s·π₁ + t·a₁ = 1 of
--     gcd(π, a) = g, either π₁ is a unit and π ∣ g ∣ a, or g is a unit and
--     b = h·(s π b + t a b) is divisible by π when π ∣ a b (`prime-irreducible`);
--   * π ∣ x is decided by the remainder of x by π;
--   * x = π·y ≠ 0 gives ν y < ν x by the strictness axiom, because x ∣ y
--     would make π a unit.
-- So `Algebra.UniformizerValuation` applies to ℤ at any prime (ν = |·|) and to
-- F[X] at any irreducible polynomial (ν = 1 + degree), without further work.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. II, §5 (Euclidean rings are
--   principal; irreducible elements of a PID are prime).
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
module Algebra.EuclideanUniformizer {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  (integral : ∀ {a b} → CommutativeRing._≈_ R (CommutativeRing._*_ R a b) (CommutativeRing.0# R) →
    CommutativeRing._≈_ R a (CommutativeRing.0# R) ⊎ CommutativeRing._≈_ R b (CommutativeRing.0# R))
  where

open CommutativeRing R hiding (zero)
import Level
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)

open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open import Algebra.CoprimePower R using (GCD; Unit)
open import Algebra.UniformizerValuation R using (Uniformizer; Dvd)
open import Algebra.EuclideanMeasure R E using (Measure; Divides)
import Algebra.EuclideanDomain
open Algebra.EuclideanDomain.Euclidean E using (ν; zero?; divmod)
open Algebra.EuclideanDomain R using (gcd-cert)
open import Data.Nat.Base using (_<_; _≤_)
import Data.Nat.Properties as ℕP
import Relation.Binary.PropositionalEquality as P
open Measure M

-- π is irreducible: nonzero, not a unit, and only trivially factorizable.
record Irreducible (π : Carrier) : Set (c Level.⊔ ℓ) where
  field
    nonzero : ¬ (π ≈ 0#)
    nonunit : ¬ Unit π
    split : ∀ a b → π ≈ a * b → Unit a ⊎ Unit b

module _ {π : Carrier} (irr : Irreducible π) where
  open Irreducible irr

  -- Irreducible elements are prime.
  prime-irreducible : ∀ {a b} → Dvd π (a * b) → Dvd π a ⊎ Dvd π b
  prime-irreducible {a} {b} (cc , ab≈) = go (gcd-cert E π a)
    where
    go : GCD π a → Dvd π a ⊎ Dvd π b
    go G with split (GCD.g G) (GCD.a₁ G) (GCD.a≈ G)
    ... | inj₂ record { inv = w ; inv-η = aw } = inj₁ (w * b₁ , (begin
          a                      ≈⟨ GCD.b≈ G ⟩
          g * b₁                 ≈⟨ *-congʳ (trans (sym (*-identityʳ g)) (*-congˡ (sym aw))) ⟩
          (g * (a₁ * w)) * b₁    ≈⟨ solve 4 (λ g x w y → (g :* (x :* w)) :* y := (g :* x) :* (w :* y)) refl g a₁ w b₁ ⟩
          (g * a₁) * (w * b₁)    ≈⟨ *-congʳ (sym (GCD.a≈ G)) ⟩
          π * (w * b₁) ∎))
      where
      g = GCD.g G
      a₁ = GCD.a₁ G
      b₁ = GCD.b₁ G
    ... | inj₁ record { inv = h ; inv-η = gh } = inj₂ (s * b * h + t * h * cc , e2)
      where
      g = GCD.g G
      a₁ = GCD.a₁ G
      b₁ = GCD.b₁ G
      s = GCD.s G
      t = GCD.t G
      e1 : g ≈ s * π + t * a
      e1 = begin
        g                           ≈⟨ sym (*-identityʳ g) ⟩
        g * 1#                      ≈⟨ *-congˡ (sym (GCD.unit G)) ⟩
        g * (s * a₁ + t * b₁)       ≈⟨ solve 5 (λ g s x t y → g :* (s :* x :+ t :* y) := s :* (g :* x) :+ t :* (g :* y)) refl g s a₁ t b₁ ⟩
        s * (g * a₁) + t * (g * b₁) ≈⟨ +-cong (*-congˡ (sym (GCD.a≈ G))) (*-congˡ (sym (GCD.b≈ G))) ⟩
        s * π + t * a               ∎
      e2 : b ≈ π * (s * b * h + t * h * cc)
      e2 = begin
        b                                   ≈⟨ trans (sym (*-identityʳ b)) (*-congˡ (sym gh)) ⟩
        b * (g * h)                         ≈⟨ *-congˡ (*-congʳ e1) ⟩
        b * ((s * π + t * a) * h)           ≈⟨ solve 6 (λ b s π t a h → b :* ((s :* π :+ t :* a) :* h) := π :* (s :* b :* h) :+ t :* h :* (a :* b)) refl b s π t a h ⟩
        π * (s * b * h) + t * h * (a * b)   ≈⟨ +-congˡ (*-congˡ ab≈) ⟩
        π * (s * b * h) + t * h * (π * cc)  ≈⟨ solve 6 (λ π s b h t cc → π :* (s :* b :* h) :+ t :* h :* (π :* cc) := π :* (s :* b :* h :+ t :* h :* cc)) refl π s b h t cc ⟩
        π * (s * b * h + t * h * cc)        ∎

  -- If π ∣ x then the remainder r of x by π is 0: r = π·s, and a nonzero
  -- multiple of π has ν ≥ ν π, while ν r < ν π.
  div? : ∀ x → Dec (Dvd π x)
  div? x with divmod x π nonzero
  ... | q , r , x≈ , small with zero? r
  ... | yes r≈0 = yes (q , trans x≈ (trans (+-congˡ r≈0) (+-identityʳ _)))
  ... | no r≢0 = no λ { (c , x≈πc) → r≢0 (zero-rem c x≈πc small) }
    where
    r≈ : ∀ c → x ≈ π * c → r ≈ π * (c + - q)
    r≈ c x≈πc = begin
      r                          ≈⟨ solve 2 (λ w r → r := (w :+ r) :+ :- w) refl (π * q) r ⟩
      (π * q + r) + - (π * q)    ≈⟨ +-congʳ (sym x≈) ⟩
      x + - (π * q)              ≈⟨ +-congʳ x≈πc ⟩
      π * c + - (π * q)          ≈⟨ solve 3 (λ π c q → π :* c :+ :- (π :* q) := π :* (c :+ :- q)) refl π c q ⟩
      π * (c + - q) ∎
    zero-rem : ∀ c → x ≈ π * c → (r ≈ 0#) ⊎ (ν r < ν π) → r ≈ 0#
    zero-rem c x≈πc sm with zero? (c + - q)
    ... | yes s≈0 = trans (r≈ c x≈πc) (trans (*-congˡ s≈0) (zeroʳ π))
    ... | no s≢0 with sm
    ... | inj₁ r≈0 = r≈0
    ... | inj₂ lt = ⊥-elim (ℕP.<-irrefl P.refl
          (ℕP.<-≤-trans lt (P.subst (ν π ≤_) (P.sym (ν-cong (r≈ c x≈πc))) (ν-mul π (c + - q) nonzero s≢0))))

  -- x = π·y ≠ 0 gives ν y < ν x.
  shrink-irreducible : ∀ {x y} → ¬ (x ≈ 0#) → x ≈ π * y → ν y < ν x
  shrink-irreducible {x} {y} x≢0 x≈ = strict x≢0 (π , trans x≈ (*-comm π y)) not-back
    where
    y≢0 : ¬ (y ≈ 0#)
    y≢0 y≈0 = x≢0 (trans x≈ (trans (*-congˡ y≈0) (zeroʳ π)))
    not-back : ¬ Divides x y
    not-back (z , y≈xz) with integral {y} {1# + - (π * z)} prod≈0
      where
      prod≈0 : y * (1# + - (π * z)) ≈ 0#
      prod≈0 = begin
        y * (1# + - (π * z))            ≈⟨ solve 3 (λ y π z → y :* (con (+ 1) :+ :- (π :* z)) := y :+ :- ((π :* y) :* z)) refl y π z ⟩
        y + - ((π * y) * z)             ≈⟨ +-congˡ (-‿cong (*-congʳ (sym x≈))) ⟩
        y + - (x * z)                   ≈⟨ +-congˡ (-‿cong (sym y≈xz)) ⟩
        y + - y                         ≈⟨ -‿inverseʳ y ⟩
        0# ∎
    ... | inj₁ y≈0 = y≢0 y≈0
    ... | inj₂ h≈0 = nonunit record { inv = z ; inv-η = begin
        π * z                           ≈⟨ sym (+-identityʳ _) ⟩
        π * z + 0#                      ≈⟨ +-congˡ (sym h≈0) ⟩
        π * z + (1# + - (π * z))        ≈⟨ solve 2 (λ w o → w :+ (o :+ :- w) := o) refl (π * z) 1# ⟩
        1# ∎ }

-- The uniformizer of an irreducible element.
irreducible-uniformizer : ∀ {π} → Irreducible π → Uniformizer
irreducible-uniformizer {π} irr = record
  { π = π
  ; π≢0 = Irreducible.nonzero irr
  ; nonunit = λ { (y , 1≈πy) → Irreducible.nonunit irr record { inv = y ; inv-η = sym 1≈πy } }
  ; integral = integral
  ; prime = prime-irreducible irr
  ; div? = div? irr
  ; ν = ν
  ; shrink = shrink-irreducible irr
  }
