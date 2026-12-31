{-# OPTIONS --safe --without-K #-}
-- Coordinate systems on a quotient, and invariance of dimension.
--
-- V is a type with a sum, a zero and an action of a field K; only O ⊞ O ≋ O is assumed about them. `Sys rel len` is a
-- K-linear isomorphism from the quotient of V by `rel` onto K^len: coordinates with coord v = coord w ⇔ rel v w,
-- additive, homogeneous and onto.
-- `expand`: every v is related to Σₛ coordₛ(v)·bₛ, where bₛ has the coordinates of the s-th unit vector.
-- `dimension-mono`: if rel₁ ⊆ rel₂ then dim V/rel₂ ≤ dim V/rel₁. The matrix of the quotient map V/rel₁ → V/rel₂ gives a
-- sequence K^ℓ₁ → K^ℓ₂ → 0 exact in the middle, and `Matrix.ExactBound.exact-bound` bounds ℓ₂ by ℓ₁.
-- `dimension-unique`: two systems for the same relation have the same length.
-- `relabel`: equivalent relations have the same coordinate systems.
-- `pullback`: a system for rel gives one for rel ∘ f, for a linear f with a section.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3, Theorem 3.1 and Corollary.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Binary.Core using (Rel)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.CoordinateSystem {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K)))
  {a e} {V : Set a} (_≋_ : Rel V e) (_⊞_ : V → V → V) (O : V) (_·_ : CommutativeRing.Carrier K → V → V)
  (O⊞O≋O : (O ⊞ O) ≋ O) where

open import Algebra.Properties.Group (CommutativeRing.+-group K) using (identityˡ-unique)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_)
open import Data.Nat.Properties using (≤-antisym; ≤-trans; ≤-reflexive; +-identityʳ)
open import Data.Vec.Functional using (foldr)
open import Function.Base using (id; _∘_)
open import Level using (_⊔_)
open import Matrix.Base (CommutativeRing.semiring K) using (I; sum; sum-cong-≋; delta-right)
open import Matrix.ExactBound K zero? inv nz1 using (Exact; exact-bound)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open CommutativeRing K using (Carrier; _≈_; _+_; _*_; 0#; refl; sym; trans; +-cong; *-cong)

record Sys {r} (rel : Rel V r) (len : ℕ) : Set (c ⊔ ℓ ⊔ a ⊔ e ⊔ r) where
  field
    coord : V → Fin len → Carrier
    rel-≋ : ∀ {v w} → v ≋ w → rel v w
    iff⇒ : ∀ {v w} → rel v w → ∀ s → coord v s ≈ coord w s
    iff⇐ : ∀ {v w} → (∀ s → coord v s ≈ coord w s) → rel v w
    add : ∀ v w s → coord (v ⊞ w) s ≈ (coord v s + coord w s)
    hom : ∀ v a s → coord (a · v) s ≈ (a * coord v s)
    onto : ∀ (y : Fin len → Carrier) → ∃ λ v → ∀ s → coord v s ≈ y s

-- Σₛ fₛ in V
vsum : ∀ {t} → (Fin t → V) → V
vsum = foldr _⊞_ O

module Derived {r} {rel : Rel V r} {len} (S : Sys rel len) where
  open Sys S

  coord-O : ∀ s → coord O s ≈ 0#
  coord-O s = identityˡ-unique (coord O s) (coord O s) (trans (sym (add O O s)) (iff⇒ (rel-≋ O⊞O≋O) s))

  coord-vsum : ∀ {t} (f : Fin t → V) s → coord (vsum f) s ≈ sum (λ i → coord (f i) s)
  coord-vsum {zero} f s = coord-O s
  coord-vsum {suc t} f s = trans (add (f zero) (vsum (f ∘ suc)) s) (+-cong refl (coord-vsum (f ∘ suc) s))

  basis : Fin len → V
  basis s = proj₁ (onto (I s))

  basis-coord : ∀ s t → coord (basis s) t ≈ I s t
  basis-coord s = proj₂ (onto (I s))

  expand : ∀ v → rel v (vsum (λ s → coord v s · basis s))
  expand v = iff⇐ λ t → sym (trans (coord-vsum (λ s → coord v s · basis s) t)
    (trans (sum-cong-≋ {len} (λ s → trans (hom (basis s) (coord v s) t) (*-cong refl (basis-coord s t))))
      (delta-right t (coord v))))

dimension-mono : ∀ {r₁ r₂} {rel₁ : Rel V r₁} {rel₂ : Rel V r₂} {ℓ₁ ℓ₂} → Sys rel₁ ℓ₁ → Sys rel₂ ℓ₂ →
  (∀ {v w} → rel₁ v w → rel₂ v w) → ℓ₂ ≤ ℓ₁
dimension-mono {ℓ₁ = ℓ₁} {ℓ₂} S₁ S₂ sub = ≤-trans (exact-bound F G exactFG) (≤-reflexive (+-identityʳ ℓ₁))
  where
  module C₁ = Sys S₁
  module C₂ = Sys S₂
  open Derived S₁ using (basis; expand)
  F : Fin ℓ₁ → Fin ℓ₂ → Carrier
  F s = C₂.coord (basis s)
  G : Fin ℓ₂ → Fin 0 → Carrier
  G _ ()
  image : ∀ v t → C₂.coord v t ≈ sum (λ s → C₁.coord v s * F s t)
  image v t = trans (C₂.iff⇒ (sub (expand v)) t)
    (trans (Derived.coord-vsum S₂ (λ s → C₁.coord v s · basis s) t)
      (sum-cong-≋ {ℓ₁} (λ s → C₂.hom (basis s) (C₁.coord v s) t)))
  exactFG : Exact F G
  exactFG x _ = let v , hv = C₂.onto x in C₁.coord v , λ t → trans (sym (hv t)) (image v t)

dimension-≤ : ∀ {r} {rel : Rel V r} {ℓ₁ ℓ₂} → Sys rel ℓ₁ → Sys rel ℓ₂ → ℓ₂ ≤ ℓ₁
dimension-≤ S₁ S₂ = dimension-mono S₁ S₂ id

dimension-unique : ∀ {r} {rel : Rel V r} {ℓ₁ ℓ₂} → Sys rel ℓ₁ → Sys rel ℓ₂ → ℓ₁ ≡ ℓ₂
dimension-unique S₁ S₂ = ≤-antisym (dimension-≤ S₂ S₁) (dimension-≤ S₁ S₂)

-- Equivalent relations have the same coordinate systems.
relabel : ∀ {r₁ r₂} {rel₁ : Rel V r₁} {rel₂ : Rel V r₂} {len} → (∀ {v w} → rel₁ v w → rel₂ v w) →
  (∀ {v w} → rel₂ v w → rel₁ v w) → Sys rel₁ len → Sys rel₂ len
relabel to from S = record
  { coord = coord ; rel-≋ = λ e → to (rel-≋ e) ; iff⇒ = λ r → iff⇒ (from r) ; iff⇐ = λ h → to (iff⇐ h)
  ; add = add ; hom = hom ; onto = onto }
  where open Sys S

-- Coordinates through a linear map f with a section g: a system for rel gives one for rel (f v) (f w).
pullback : ∀ {r} {rel : Rel V r} {len} (f g : V → V) → (∀ {v w} → v ≋ w → f v ≋ f w) →
  (∀ v w → f (v ⊞ w) ≋ (f v ⊞ f w)) → (∀ a v → f (a · v) ≋ (a · f v)) → (∀ v → f (g v) ≋ v) →
  Sys rel len → Sys (λ v w → rel (f v) (f w)) len
pullback f g f-cong f-add f-hom section S = record
  { coord = λ v → coord (f v)
  ; rel-≋ = λ e → rel-≋ (f-cong e)
  ; iff⇒ = iff⇒
  ; iff⇐ = iff⇐
  ; add = λ v w s → trans (iff⇒ (rel-≋ (f-add v w)) s) (add (f v) (f w) s)
  ; hom = λ v a s → trans (iff⇒ (rel-≋ (f-hom a v)) s) (hom (f v) a s)
  ; onto = λ y → g (proj₁ (onto y)) , λ s → trans (iff⇒ (rel-≋ (section (proj₁ (onto y)))) s) (proj₂ (onto y) s)
  }
  where open Sys S
