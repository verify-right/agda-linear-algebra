{-# OPTIONS --safe --without-K #-}
-- Matrices placed one above the other, or side by side, over any set of entries.
--
-- A matrix is a vector of rows, so `vcat` is concatenation of vectors and `hcat` concatenates
-- each row. Both are `Data.Vec.Functional._++_`; the laws below are its laws.
--   computation:   the blocks of `vcat A B` are A and B            (`vcat-top`, `vcat-bottom`)
--   elimination:   a property of all rows of A and of B holds for all rows of `vcat A B`   (`vcat-elim`)
--   interchange:   hcat (vcat A B) (vcat C D) = vcat (hcat A C) (hcat B D)                 (`interchange`)
--   transposition: (vcat A B)ᵀ = hcat Aᵀ Bᵀ                                               (`vcat-transpose`)
-- No operation on entries is needed. `Matrix.BlockCat` gives the products of such matrices.
module Matrix.Concat where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Vec.Functional using (_++_)
open import Data.Vec.Functional.Properties using (lookup-++ˡ; lookup-++ʳ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module _ {a} {A : Set a} where

  -- Rows of the first matrix above rows of the second.
  vcat : ∀ {p q n} → (Fin p → Fin n → A) → (Fin q → Fin n → A) → Fin (p + q) → Fin n → A
  vcat U V = U ++ V

  -- Columns of the first matrix before columns of the second.
  hcat : ∀ {m p q} → (Fin m → Fin p → A) → (Fin m → Fin q → A) → Fin m → Fin (p + q) → A
  hcat U V i = U i ++ V i

  vcat-top : ∀ {p q n} (U : Fin p → Fin n → A) (V : Fin q → Fin n → A) (i : Fin p) → vcat U V (i ↑ˡ q) ≡ U i
  vcat-top U V = lookup-++ˡ U V

  vcat-bottom : ∀ {p q n} (U : Fin p → Fin n → A) (V : Fin q → Fin n → A) (i : Fin q) → vcat U V (p ↑ʳ i) ≡ V i
  vcat-bottom U V = lookup-++ʳ U V

  hcat-left : ∀ {m p q} (U : Fin m → Fin p → A) (V : Fin m → Fin q → A) (i : Fin m) (j : Fin p) →
    hcat U V i (j ↑ˡ q) ≡ U i j
  hcat-left U V i = lookup-++ˡ (U i) (V i)

  hcat-right : ∀ {m p q} (U : Fin m → Fin p → A) (V : Fin m → Fin q → A) (i : Fin m) (j : Fin q) →
    hcat U V i (p ↑ʳ j) ≡ V i j
  hcat-right U V i = lookup-++ʳ (U i) (V i)

  vcat-elim : ∀ {r p q n} (R : (Fin n → A) → Set r) (U : Fin p → Fin n → A) (V : Fin q → Fin n → A) →
    (∀ i → R (U i)) → (∀ i → R (V i)) → ∀ i → R (vcat U V i)
  vcat-elim {p = p} R U V top bottom i with splitAt p i
  ... | inj₁ k = top k
  ... | inj₂ k = bottom k

  interchange : ∀ {m n p q} (U : Fin p → Fin m → A) (V : Fin q → Fin m → A) (W : Fin p → Fin n → A) (X : Fin q → Fin n → A) →
    ∀ i j → hcat (vcat U V) (vcat W X) i j ≡ vcat (hcat U W) (hcat V X) i j
  interchange {p = p} U V W X i j with splitAt p i
  ... | inj₁ _ = refl
  ... | inj₂ _ = refl

  -- The transpose of a stack joins the transposes.
  vcat-transpose : ∀ {p q n} (U : Fin p → Fin n → A) (V : Fin q → Fin n → A) → ∀ i j →
    vcat U V i j ≡ hcat (λ j i → U i j) (λ j i → V i j) j i
  vcat-transpose {p = p} U V i j with splitAt p i
  ... | inj₁ _ = refl
  ... | inj₂ _ = refl
