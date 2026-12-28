{-# OPTIONS --safe --without-K #-}
-- Kernel bases of nested constraint sets.
--
-- If A″ ⊆ A′ (as subsets of the first index set), every kernel vector of the stacked constraints of A′ satisfies those
-- of A″ (`kernel-subset`), so K(A′) = K(A″)·(Coord(A″)·K(A′)) (`kernel-chain`, from `KernelFactor.kernel-factor`), and the
-- change-of-basis matrices compose: T(A,A″)·T(A″,A′) = T(A,A′) (`T-compose`), where T(A,A′) = Coord(A)·K(A′).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.KernelSubset {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m r n : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; cong; trans; sym)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; dot; Matrix)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (Coord; K; kernel-generators)
open import LinearAlgebra.KernelFactor isField inverse nontrivial using (kernel-factor)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ)
open import Presentation.ProductArrangementChains isField inverse nontrivial Rs Rs using (stackU)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-congˡ)
open import Presentation.Image isField inverse nontrivial using (dot-zeroRow)
open import Data.Nat.Base using (_*_)
open import Data.Fin.Base using (quotient)

Sub : Vec Bool m → Vec Bool m → Set
Sub A″ A′ = ∀ i → lookup A″ i ≡ true → lookup A′ i ≡ true

-- Rows of the smaller stack are rows of the larger stack, or zero.
row-sub : ∀ {A″ A′ : Vec Bool m} → Sub A″ A′ → ∀ (x : Fin (m * r)) (c : Fin n) →
  lookup A″ (quotient {m} r x) ≡ true → stackU Rs A″ x c ≡ stackU Rs A′ x c
row-sub {A″} {A′} sub x c e rewrite e | sub _ e = refl

row-zero : ∀ {A″ : Vec Bool m} (x : Fin (m * r)) (c : Fin n) → lookup A″ (quotient {m} r x) ≡ false → stackU Rs A″ x c ≡ 𝟘
row-zero {A″} x c e rewrite e = refl

kernel-subset : ∀ {A″ A′ : Vec Bool m} → Sub A″ A′ → ∀ {k} (K′ : Matrix n k) → (∀ x l → (stackU Rs A′ ∙ K′) x l ≡ 𝟘) →
  ∀ (x : Fin (m * r)) (l : Fin k) → (stackU Rs A″ ∙ K′) x l ≡ 𝟘
kernel-subset {A″} {A′} sub K′ ker x l = go _ refl
  where
  go : ∀ b → lookup A″ (quotient {m} r x) ≡ b → (stackU Rs A″ ∙ K′) x l ≡ 𝟘
  go true e = trans (dot-congˡ (stackU Rs A″ x) (stackU Rs A′ x) (λ c → K′ c l) (λ c → row-sub {A″} {A′} sub x c e)) (ker x l)
  go false e = dot-zeroRow (stackU Rs A″ x) (λ c → K′ c l) (λ c → row-zero {A″} x c e)

kernel-chain : ∀ {A″ A′ : Vec Bool m} → Sub A″ A′ →
  K (stackU Rs A′) ≈ (K (stackU Rs A″) ∙ (Coord (stackU Rs A″) ∙ K (stackU Rs A′)))
kernel-chain {A″} {A′} sub = kernel-factor (stackU Rs A″) (K (stackU Rs A′))
  (kernel-subset {A″} {A′} sub (K (stackU Rs A′)) (kernel-generators (stackU Rs A′)))

-- Change of basis from the kernel basis at A′ to the coordinates at A.
T-compose : ∀ (A : Vec Bool m) {A″ A′ : Vec Bool m} → Sub A″ A′ →
  ((Coord (stackU Rs A) ∙ K (stackU Rs A″)) ∙ (Coord (stackU Rs A″) ∙ K (stackU Rs A′))) ≈ (Coord (stackU Rs A) ∙ K (stackU Rs A′))
T-compose A {A″} {A′} sub = ≈-trans (∙-assoc (Coord (stackU Rs A)) (K (stackU Rs A″)) (Coord (stackU Rs A″) ∙ K (stackU Rs A′)))
  (∙-congʳ (Coord (stackU Rs A)) (≈-sym (kernel-chain {A″} {A′} sub)))
