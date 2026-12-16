{-# OPTIONS --safe --without-K #-}
-- Finitely presented modules as presentation matrices and the maps between them (Freyd-category style).
-- An object is a matrix ρ : rel × gen.  A map A → B is a datum f : genA × genB with a witness w : relA × relB
-- such that  ρA·f ≋ w·ρB  (f sends relations to relations).  Composition and identities are matrix products.
-- Reference: Posur, "A constructive approach to Freyd categories", Appl. Categ. Struct. 29 (2021), Def. 3.1.
-- `≈P` is equality modulo relations (reflexive, symmetric, transitive). `∘-congˡ`, `∘-congʳ`: composition respects `≈P`; identity and associativity hold on data, hence up to `≈P`. The cokernel is not yet formalized.
open import Algebra.Bundles using (Semiring)
module Freyd.Presentation {c ℓ} (R : Semiring c ℓ) where

open import Matrix.Base R using (Matrix; _·_; _≋_; I; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityˡ; ·-identityʳ)
open import Data.Nat.Base using (ℕ)
open import Level using (_⊔_)

record Obj : Set c where
  constructor obj
  field gen rel : ℕ
        ρ : Matrix rel gen

open Obj

record Map (A B : Obj) : Set (c ⊔ ℓ) where
  constructor map
  field datum : Matrix (gen A) (gen B)
        witness : Matrix (rel A) (rel B)
        respects : ρ A · datum ≋ witness · ρ B

open Map

idM : ∀ A → Map A A
idM A = map I I (≋-trans (·-identityʳ _) (≋-sym (·-identityˡ _)))

infixr 9 _∘_
_∘_ : ∀ {A B C} → Map B C → Map A B → Map A C
_∘_ {A} {B} {C} g f = map (datum f · datum g) (witness f · witness g)
  (≋-trans (≋-sym (·-assoc (ρ A) (datum f) (datum g)))
  (≋-trans (·-cong (respects f) ≋-refl)
  (≋-trans (·-assoc (witness f) (ρ B) (datum g))
  (≋-trans (·-cong ≋-refl (respects g))
           (≋-sym (·-assoc (witness f) (witness g) (ρ C)))))))

------------------------------------------------------------------------
-- Equality of maps modulo relations: f ≈ g when  datum f + h·ρB ≋ datum g + h′·ρB  for some h, h′.
-- (Over a ring this is  datum f − datum g = h·ρB; the two-sided form needs no negation.)

open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃; _,_; Σ)
open Semiring R using (_+_; 0#; +-cong; +-assoc; +-comm; +-identityʳ; trans; sym; refl)
open import Matrix.Base R using (sum-cong-≋)
open import Algebra.Properties.CommutativeMonoid.Sum (Semiring.+-commutativeMonoid R) using (∑-distrib-+)
open import Data.Fin.Base using (Fin)

_⊞_ : ∀ {m n} → Matrix m n → Matrix m n → Matrix m n
(A ⊞ B) i j = A i j + B i j

⊞-cong : ∀ {m n} {A A′ B B′ : Matrix m n} → A ≋ A′ → B ≋ B′ → A ⊞ B ≋ A′ ⊞ B′
⊞-cong e f i j = +-cong (e i j) (f i j)

⊞-assoc : ∀ {m n} (A B C : Matrix m n) → (A ⊞ B) ⊞ C ≋ A ⊞ (B ⊞ C)
⊞-assoc A B C i j = +-assoc _ _ _

⊞-comm : ∀ {m n} (A B : Matrix m n) → A ⊞ B ≋ B ⊞ A
⊞-comm A B i j = +-comm _ _

·-distribʳ-⊞ : ∀ {m k n} (A B : Matrix m k) (C : Matrix k n) → (A ⊞ B) · C ≋ (A · C) ⊞ (B · C)
·-distribʳ-⊞ {k = k} A B C i j = trans (sum-cong-≋ {k} (λ l → Semiring.distribʳ R (C l j) (A i l) (B i l))) (∑-distrib-+ (λ l → A i l * C l j) (λ l → B i l * C l j))
  where open Semiring R using (_*_)

record _≈P_ {A B : Obj} (f g : Map A B) : Set (c ⊔ ℓ) where
  constructor equal
  field
    h h′ : Matrix (gen A) (rel B)
    eq : (datum f ⊞ (h · ρ B)) ≋ (datum g ⊞ (h′ · ρ B))

≈P-refl : ∀ {A B} {f : Map A B} → f ≈P f
≈P-refl {f = f} = equal (λ _ _ → 0#) (λ _ _ → 0#) ≋-refl

≈P-sym : ∀ {A B} {f g : Map A B} → f ≈P g → g ≈P f
≈P-sym (equal h h′ e) = equal h′ h (≋-sym e)

≈P-trans : ∀ {A B} {f g k : Map A B} → f ≈P g → g ≈P k → f ≈P k
≈P-trans {A} {B} {f} {g} {k} (equal h h′ e) (equal l l′ e′) = equal (h ⊞ l) (h′ ⊞ l′) chain
  where
  ρ′ = ρ B
  chain : (datum f ⊞ ((h ⊞ l) · ρ′)) ≋ (datum k ⊞ ((h′ ⊞ l′) · ρ′))
  chain = ≋-trans (⊞-cong ≋-refl (·-distribʳ-⊞ h l ρ′))
          (≋-trans (≋-sym (⊞-assoc (datum f) (h · ρ′) (l · ρ′)))
          (≋-trans (⊞-cong e ≋-refl)
          (≋-trans (⊞-assoc (datum g) (h′ · ρ′) (l · ρ′))
          (≋-trans (⊞-cong ≋-refl (⊞-comm (h′ · ρ′) (l · ρ′)))
          (≋-trans (≋-sym (⊞-assoc (datum g) (l · ρ′) (h′ · ρ′)))
          (≋-trans (⊞-cong e′ ≋-refl)
          (≋-trans (⊞-assoc (datum k) (l′ · ρ′) (h′ · ρ′))
          (≋-trans (⊞-cong ≋-refl (⊞-comm (l′ · ρ′) (h′ · ρ′)))
                   (⊞-cong ≋-refl (≋-sym (·-distribʳ-⊞ h′ l′ ρ′)))))))))))

·-distribˡ-⊞ : ∀ {m k n} (A : Matrix m k) (B C : Matrix k n) → A · (B ⊞ C) ≋ (A · B) ⊞ (A · C)
·-distribˡ-⊞ {k = k} A B C i j = trans (sum-cong-≋ {k} (λ l → Semiring.distribˡ R (A i l) (B l j) (C l j))) (∑-distrib-+ (λ l → A i l * B l j) (λ l → A i l * C l j))
  where open Semiring R using (_*_)

-- Composition respects ≈P in both arguments.
∘-congʳ : ∀ {A B C} {f g : Map A B} (k : Map B C) → f ≈P g → (k ∘ f) ≈P (k ∘ g)
∘-congʳ {A} {B} {C} {f} {g} k (equal h h′ e) = equal (h · witness k) (h′ · witness k) (≋-trans step (≋-trans (·-cong e ≋-refl) step′))
  where
  move : ∀ (x : Matrix (gen A) (rel B)) → (x · witness k) · ρ C ≋ (x · ρ B) · datum k
  move x = ≋-trans (·-assoc x (witness k) (ρ C)) (≋-trans (·-cong ≋-refl (≋-sym (respects k))) (≋-sym (·-assoc x (ρ B) (datum k))))
  step : ((datum (k ∘ f)) ⊞ ((h · witness k) · ρ C)) ≋ ((datum f ⊞ (h · ρ B)) · datum k)
  step = ≋-trans (⊞-cong ≋-refl (move h)) (≋-sym (·-distribʳ-⊞ (datum f) (h · ρ B) (datum k)))
  step′ : ((datum g ⊞ (h′ · ρ B)) · datum k) ≋ ((datum (k ∘ g)) ⊞ ((h′ · witness k) · ρ C))
  step′ = ≋-trans (·-distribʳ-⊞ (datum g) (h′ · ρ B) (datum k)) (⊞-cong ≋-refl (≋-sym (move h′)))

∘-congˡ : ∀ {A′ A B} {f g : Map A B} (e : Map A′ A) → f ≈P g → (f ∘ e) ≈P (g ∘ e)
∘-congˡ {A′} {A} {B} {f} {g} e (equal h h′ q) = equal (datum e · h) (datum e · h′) (≋-trans step (≋-trans (·-cong ≋-refl q) step′))
  where
  step : (datum (f ∘ e) ⊞ ((datum e · h) · ρ B)) ≋ (datum e · (datum f ⊞ (h · ρ B)))
  step = ≋-trans (⊞-cong ≋-refl (·-assoc (datum e) h (ρ B))) (≋-sym (·-distribˡ-⊞ (datum e) (datum f) (h · ρ B)))
  step′ : (datum e · (datum g ⊞ (h′ · ρ B))) ≋ (datum (g ∘ e) ⊞ ((datum e · h′) · ρ B))
  step′ = ≋-trans (·-distribˡ-⊞ (datum e) (datum g) (h′ · ρ B)) (⊞-cong ≋-refl (≋-sym (·-assoc (datum e) h′ (ρ B))))

-- Maps with equal data are equal modulo relations.
open import Matrix.Base R using (sum-zero)
open Semiring R using (zeroˡ; _≈_)

≋⇒≈P : ∀ {A B} {f g : Map A B} → datum f ≋ datum g → f ≈P g
≋⇒≈P {A} {B} {f} {g} e = equal Z Z (λ i j → trans (+-cong refl (zero-row i j)) (trans (+-identityʳ _) (trans (e i j) (sym (trans (+-cong refl (zero-row i j)) (+-identityʳ _))))))
  where
  Z : Matrix (gen A) (rel B)
  Z _ _ = 0#
  zero-row : ∀ i j → ((Z · ρ B) i j) ≈ 0#
  zero-row i j = trans (sum-cong-≋ {rel B} (λ l → zeroˡ _)) (sum-zero (rel B))

-- Category laws up to ≈P (they hold on data).
∘-identityˡ : ∀ {A B} (f : Map A B) → (idM B ∘ f) ≈P f
∘-identityˡ f = ≋⇒≈P (·-identityʳ (datum f))

∘-identityʳ : ∀ {A B} (f : Map A B) → (f ∘ idM A) ≈P f
∘-identityʳ f = ≋⇒≈P (·-identityˡ (datum f))

∘-assoc : ∀ {A B C D} (f : Map A B) (g : Map B C) (k : Map C D) → ((k ∘ g) ∘ f) ≈P (k ∘ (g ∘ f))
∘-assoc f g k = ≋⇒≈P (≋-sym (·-assoc (datum f) (datum g) (datum k)))
