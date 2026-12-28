{-# OPTIONS --safe --without-K #-}
-- Nullity as an additive valuation with an exact correction: a second instance of `Arithmetic.DefectCalculus`.
--
-- Objects are dimensions, a morphism X ⇒ Y is a Y × X matrix over a finite field, read as the map 𝔽^X → 𝔽^Y, and
-- composition is the matrix product. The defect of a map is its nullity, dim ker. Sylvester's inequality, proved in
-- `LinearAlgebra.ImageCount.Product.nullity-product` of agda-linear-algebra, says
--     nullity (g ∘ f) ≤ nullity g + nullity f,
-- so defining corr g f as the difference makes the exact law of `DefectCalculus` hold:
--     nullity (g ∘ f) + corr g f ≡ nullity g + nullity f                     (`nullity-defect`).
-- The correction is the dimension of the part of ker g that the image of f misses, and it is zero exactly when
-- nullity is additive along the composite.
--
-- Why this matters: `Arithmetic.DefectCalculus` was built for the shtuka defect (`Arithmetic.ShtukaExact`), whose
-- correction is a length of a finite torsion quotient. This instance shows the interface is not about lengths: the
-- same subadditivity, additivity criterion, cocycle identity and iteration bound hold for linear-algebraic nullity,
-- with Sylvester's inequality as the only input. The two instances have nothing in common beyond the law, which is
-- the evidence that the abstraction earns its place.
--
-- Source of the inequality: J. J. Sylvester (1884); S. Lang, *Linear Algebra*, 3rd ed., Chapter IV §3. The Agda proof
-- counts kernel fibres over a finite field and is in agda-linear-algebra, not here.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.NullityDefect {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_+_; _∸_; _≤_)
open import Data.Nat.Properties using (m+[n∸m]≡n)
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import Arithmetic.DefectCalculus using (DefectCalculus)

-- A morphism X ⇒ Y is a Y × X matrix.
Map : ℕ → ℕ → Set
Map X Y = Matrix Y X

compose : ∀ {X Y Z} → Map Y Z → Map X Y → Map X Z
compose g f = g ∙ f

δ : ∀ {X Y} → Map X Y → ℕ
δ {X} f = Solve.nullity f

corr : ∀ {X Y Z} → Map Y Z → Map X Y → ℕ
corr g f = (δ g + δ f) ∸ δ (compose g f)

sylvester-nullity : ∀ {X Y Z} (g : Map Y Z) (f : Map X Y) → δ (compose g f) ≤ (δ g + δ f)
sylvester-nullity g f = Product.nullity-product g f

exact : ∀ {X Y Z} (g : Map Y Z) (f : Map X Y) → δ (compose g f) + corr g f ≡ (δ g + δ f)
exact g f = m+[n∸m]≡n (sylvester-nullity g f)

nullity-defect : DefectCalculus ℕ Map
nullity-defect = record { _∘_ = compose ; δ = δ ; corr = corr ; exact = exact }

-- The derived laws of the interface, now available for nullity.
open DefectCalculus nullity-defect public using (subadditive; additive-iff; cocycle)
