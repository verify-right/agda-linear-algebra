{-# OPTIONS --safe --without-K #-}
-- Over a ring, equality of Freyd maps modulo relations has the one-sided form  datum f = datum g + H·ρB.
-- (`≈P` is the two-sided form  datum f + h·ρB = datum g + h′·ρB, meaningful over any semiring.)
-- Consequence: the cokernel universal property can be stated with the categorical premise  g ∘ f ≈P 0.
-- Over ℕ the two forms differ (rows (1,1), (2,1) make (1,0) equivalent to 0 although it is not in their nonnegative span),
-- so the bridge is stated for rings only.
open import Algebra.Bundles using (CommutativeRing)
import Level
module Freyd.RingBridge {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; semiring; refl; sym; trans; +-cong; +-assoc; +-comm; +-identityʳ; +-identityˡ; -‿inverseʳ; zeroˡ; *-cong)
open import Matrix.Base semiring using (Matrix; sum; sum-zero; sum-cong-≋; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong)
open import Freyd.Presentation semiring using (Obj; Map; map; _∘_; _≈P_; equal; _⊞_; ⊞-cong; ⊞-assoc; ⊞-comm; ·-distribʳ-⊞)
open import Freyd.Cokernel semiring using (zeroMap; coker; π; cokernel-lift)
open Obj
open Map
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)

negM : ∀ {m n} → Matrix m n → Matrix m n
negM A i j = - A i j

-- A ⊞ (−A) ≋ 0 entrywise, and (A ⊞ −A)·ρ ≋ 0.
⊞-neg : ∀ {m n} (A : Matrix m n) → A ⊞ negM A ≋ (λ _ _ → 0#)
⊞-neg A i j = -‿inverseʳ (A i j)

zero-· : ∀ {m k n} (B : Matrix k n) → ((λ (_ : Fin m) (_ : Fin k) → 0#) · B) ≋ (λ _ _ → 0#)
zero-· {k = k} B i j = trans (sum-cong-≋ {k} (λ l → zeroˡ _)) (sum-zero k)

-- One-sided equality.
record _≈¹_ {A B : Obj} (f g : Map A B) : Set (c Level.⊔ ℓ) where
  constructor one
  field H : Matrix (gen A) (rel B)
        eq : datum f ≋ (datum g ⊞ (H · ρ B))

≈P⇒≈¹ : ∀ {A B} {f g : Map A B} → f ≈P g → f ≈¹ g
≈P⇒≈¹ {A} {B} {f} {g} (equal h h′ e) = one (h′ ⊞ negM h) entry
  where
  ρ′ = ρ B
  entry : datum f ≋ (datum g ⊞ ((h′ ⊞ negM h) · ρ′))
  entry i j = trans (sym (+-identityʳ _)) (trans (+-cong refl (sym (cancel i j))) (trans (sym (+-assoc _ _ _))
    (trans (+-cong (e i j) refl) (trans (+-assoc _ _ _) (+-cong refl (sym (·-distribʳ-⊞ h′ (negM h) ρ′ i j)))))))
    where
    cancel : ∀ i j → (h · ρ′) i j + ((negM h · ρ′) i j) ≈ 0#
    cancel i j = trans (sym (·-distribʳ-⊞ h (negM h) ρ′ i j)) (trans (sum-cong-≋ {rel B} (λ l → trans (*-cong (⊞-neg h i l) refl) (zeroˡ _))) (sum-zero (rel B)))

≈¹⇒≈P : ∀ {A B} {f g : Map A B} → f ≈¹ g → f ≈P g
≈¹⇒≈P {A} {B} {f} {g} (one H e) = equal Z H (λ i j → trans (+-cong refl (zero-· (ρ B) i j)) (trans (+-identityʳ _) (e i j)))
  where Z : Matrix (gen A) (rel B)
        Z _ _ = 0#

-- The categorical premise  g ∘ f ≈ 0  gives the witness  datum f · datum g = k · ρC  used by `cokernel-lift`.
kills : ∀ {A B C} (f : Map A B) (g : Map B C) → (g ∘ f) ≈P zeroMap A C → ∃ λ k → (datum f · datum g) ≋ (k · ρ C)
kills {A} {B} {C} f g p with ≈P⇒≈¹ p
... | one H e = H , (λ i j → trans (e i j) (+-identityˡ _))

cokernel-lift-ring : ∀ {A B C} (f : Map A B) (g : Map B C) → (g ∘ f) ≈P zeroMap A C → Map (coker f) C
cokernel-lift-ring f g p = cokernel-lift f g (kills f g p)
