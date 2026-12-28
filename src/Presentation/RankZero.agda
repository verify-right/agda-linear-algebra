{-# OPTIONS --safe --without-K #-}
-- A matrix of rank 0 annihilates every vector, hence is the zero matrix.
-- Elimination with no pivot only produces `free` steps, and `Fits` of such a shape is trivial.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.RankZero {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Data.Unit.Base using (tt)
open import Data.Vec.Functional using (tail)
open import Relation.Binary.PropositionalEquality using (refl; trans; sym)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-col)

all-fits : ∀ {k} (e : Echelon k) → pivots e ≡ 0 → ∀ x → Fits e x
all-fits end p x = tt
all-fits (free e) p x = all-fits e p (tail x)
all-fits (pivot r e) () x

rank-zero-kernel : ∀ {m n} (H : Matrix m n) → Solve.rank H ≡ 0 → ∀ x → Kernel H x
rank-zero-kernel H p x = backward (eliminate H) x (all-fits (Solve.e H) p x)

rank-zero : ∀ {m n} (H : Matrix m n) → Solve.rank H ≡ 0 → ∀ i j → H i j ≡ 𝟘
rank-zero {n = n} H p i j = trans (sym (dot-col (H i) j)) (rank-zero-kernel H p (λ l → Id n l j) i)
