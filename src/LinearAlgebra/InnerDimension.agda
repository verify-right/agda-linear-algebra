{-# OPTIONS --safe --without-K #-}
-- An identity matrix factors only through an inner dimension at least its size.
-- If X (r × k) and Y (k × r) satisfy X·Y = I_r over a finite field, then
-- r = rank I_r = rank (X·Y) ≤ rank X ≤ k.
-- Used for flattening-rank lower bounds: an r × r identity subblock of a
-- matrix forces every factorization of the matrix to have inner dimension ≥ r.
-- Reference: standard; Lang, Linear Algebra, Ch. IV §3 (rank of a product).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.InnerDimension {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (sym)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-cong; rank≤columns; rank-identity)

identity-factor-≤ : ∀ {r k} (X : Matrix r k) (Y : Matrix k r) →
  (∀ i l → (X ∙ Y) i l ≡ Id r i l) → r ≤ k
identity-factor-≤ {r} X Y XY =
  ≤-trans (≤-reflexive (sym (rank-identity r)))
    (≤-trans (≤-reflexive (sym (rank-cong XY)))
      (≤-trans (Product.rank-productʳ X Y) (rank≤columns X)))
