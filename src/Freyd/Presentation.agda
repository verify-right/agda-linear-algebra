{-# OPTIONS --safe --without-K #-}
-- Finitely presented modules as presentation matrices and the maps between them (Freyd-category style).
-- An object is a matrix ρ : rel × gen.  A map A → B is a datum f : genA × genB with a witness w : relA × relB
-- such that  ρA·f ≋ w·ρB  (f sends relations to relations).  Composition and identities are matrix products.
-- Reference: Posur, "A constructive approach to Freyd categories", Appl. Categ. Struct. 29 (2021), Def. 3.1.
-- Quotient equality of maps and the cokernel are not formalized here.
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
