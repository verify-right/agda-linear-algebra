{-# OPTIONS --safe --without-K #-}
-- A non-distributive arrangement over F₂: in F₂³ let A₁ = ker x₁, A₂ = ker x₂ and L = ⟨e₁ + e₂⟩ = ker x₃ ∩ ker(x₁ + x₂).
-- Then e₁ + e₂ ∈ L ∩ (A₁ + A₂) (`in-meet-of-sum`), but no y ∈ L ∩ A₁, z ∈ L ∩ A₂ have y + z = e₁ + e₂
-- (`not-in-sum-of-meets`; in fact L ∩ A₁ = L ∩ A₂ = 0). So L ∩ (A₁ + A₂) ≠ (L ∩ A₁) + (L ∩ A₂), and by
-- `Algebra.AdaptedDistributive` no basis of F₂³ is adapted to {A₁, A₂, L}. Its arrangement complex (with A₃ = ker x₃)
-- is nevertheless acyclic (computed in experiments/homology/product_kunneth.py; not formalized here).
module Presentation.NonDistributiveF2 where

open import Data.Bool.Base using (Bool; true; false; _xor_)
open import Data.Product.Base using (_×_; _,_; Σ-syntax; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong)
open import Relation.Nullary using (¬_)

-- Vectors of F₂³ as triples; addition is xor.
record V3 : Set where
  constructor ⟨_,_,_⟩
  field x₁ x₂ x₃ : Bool
open V3

_+_ : V3 → V3 → V3
⟨ a , b , c ⟩ + ⟨ a′ , b′ , c′ ⟩ = ⟨ a xor a′ , b xor b′ , c xor c′ ⟩

A₁ A₂ L : V3 → Set
A₁ v = x₁ v ≡ false
A₂ v = x₂ v ≡ false
L v = (x₃ v ≡ false) × (x₁ v ≡ x₂ v)

e₁+e₂ : V3
e₁+e₂ = ⟨ true , true , false ⟩

in-meet-of-sum : L e₁+e₂ × Σ[ y ∈ V3 ] Σ[ z ∈ V3 ] (A₁ y × A₂ z × (y + z ≡ e₁+e₂))
in-meet-of-sum = (refl , refl) , ⟨ false , true , false ⟩ , ⟨ true , false , false ⟩ , refl , refl , refl

-- L ∩ A₁ = 0 and L ∩ A₂ = 0 in the first two coordinates.
private
  first-zero : ∀ y z → L y → A₁ y → L z → A₂ z → x₁ (y + z) ≡ false
  first-zero ⟨ false , b , c ⟩ ⟨ false , b′ , c′ ⟩ ly ay lz az = refl
  first-zero ⟨ true , b , c ⟩ z ly () lz az
  first-zero ⟨ false , b , c ⟩ ⟨ true , b′ , c′ ⟩ ly ay (_ , e) az = absurd (trans e az)
    where absurd : true ≡ false → _
          absurd ()

not-in-sum-of-meets : ∀ y z → L y → A₁ y → L z → A₂ z → ¬ (y + z ≡ e₁+e₂)
not-in-sum-of-meets y z ly ay lz az e with trans (sym (cong x₁ e)) (first-zero y z ly ay lz az)
... | ()
