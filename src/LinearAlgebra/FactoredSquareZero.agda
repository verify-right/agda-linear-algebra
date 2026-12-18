{-# OPTIONS --safe --without-K #-}
-- Square-zero matrices X = C·E with C left invertible and E right invertible.
--
-- Let C : n × L have a left inverse Lc (Lc·C = I) and E : L × n a right inverse SE (E·SE = I). Then X = C·E satisfies
--   Lc·X = E, X·SE = C                                                 (`LcX`, `XSE`),
--   rank X = L                                                          (`rank-CE`),
--   X·X = 0  ⇔  E·C = 0                                                 (`square-zero⇔`).
-- So the square-zero matrices of rank L are the products C·E with E·C = 0, the algebraic core of the count
-- #S·|GL_L| = #{(C, E)}.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FactoredSquareZero {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

import Data.Nat.Properties as NP
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; _×_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-identity; rank-cong)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (rank≤rows)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-right; zero-left; zero-right)
open CommutativeRing Field using (0#)

module _ {n L} (C : Matrix n L) (E : Matrix L n) (Lc : Matrix L n) (SE : Matrix n L)
  (LcC : Lc ∙ C ≈ Id L) (ESE : E ∙ SE ≈ Id L) where

  X : Matrix n n
  X = C ∙ E

  -- Lc·X = E.
  LcX : Lc ∙ X ≈ E
  LcX = ≈-trans (≈-sym (∙-assoc Lc C E)) (≈-trans (∙-congˡ E LcC) (Id-left E))

  -- X·SE = C.
  XSE : X ∙ SE ≈ C
  XSE = ≈-trans (∙-assoc C E SE) (≈-trans (∙-congʳ C ESE) (Id-right C))

  private
    IdE : Id L ≈ (Lc ∙ X) ∙ SE
    IdE = ≈-trans (≈-sym ESE) (≈-sym (∙-congˡ SE LcX))

  rank-CE : Solve.rank X ≡ L
  rank-CE = NP.≤-antisym
    (NP.≤-trans (rank-product C E) (rank≤rows E))
    (NP.≤-trans (NP.≤-reflexive (sym (rank-identity L)))
      (NP.≤-trans (NP.≤-reflexive (rank-cong IdE)) (NP.≤-trans (Product.rank-productʳ (Lc ∙ X) SE) (rank-product Lc X))))

  private
    Y : Matrix L n
    Y = (E ∙ C) ∙ E

    XX : X ∙ X ≈ C ∙ Y
    XX = ≈-trans (∙-assoc C E X) (∙-congʳ C (≈-sym (∙-assoc E C E)))

    back1 : Lc ∙ (C ∙ Y) ≈ Y
    back1 = ≈-trans (≈-sym (∙-assoc Lc C Y)) (≈-trans (∙-congˡ Y LcC) (Id-left Y))

    back2 : Y ∙ SE ≈ E ∙ C
    back2 = ≈-trans (∙-assoc (E ∙ C) E SE) (≈-trans (∙-congʳ (E ∙ C) ESE) (Id-right (E ∙ C)))

  square-zero⇒ : (∀ i j → (X ∙ X) i j ≡ 0#) → ∀ i j → (E ∙ C) i j ≡ 0#
  square-zero⇒ hyp i j = trans (≈-sym back2 i j) (trans (∙-congˡ SE (≈-sym back1) i j)
    (trans (∙-congˡ SE (∙-congʳ Lc (≈-sym XX)) i j) (zero-left {A = Lc ∙ (X ∙ X)} SE (zero-right Lc {B = X ∙ X} hyp) i j)))

  square-zero⇐ : (∀ i j → (E ∙ C) i j ≡ 0#) → ∀ i j → (X ∙ X) i j ≡ 0#
  square-zero⇐ hyp i j = trans (XX i j) (zero-right C {B = Y} (zero-left {A = E ∙ C} E hyp) i j)
