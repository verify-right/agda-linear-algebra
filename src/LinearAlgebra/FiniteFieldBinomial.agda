{-# OPTIONS --safe --without-K #-}
-- In a field with q = m + 1 elements, C(q, i)·1 = 0 for 0 < i < q
-- (`finite-field-binomial-vanishing`).
--
-- The q elements of Fin q are distinct roots of X^q − X by
-- `LinearAlgebra.FiniteFieldFrobenius.frobenius`. The general argument
-- (G = Σ (C(q,i)·1) X^i has q coefficients and q roots) is
-- `Algebra.Polynomial.FiniteFieldBinomial` in agda-polynomial-algebra.
-- The result is the hypothesis of `Algebra.BinomialVanishing.Vanishing`
-- and `Algebra.Polynomial.HasseFrobenius`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter V, §5.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FiniteFieldBinomial {m : ℕ}
  {_⊕_ _⊗_ : Fin (suc m) → Fin (suc m) → Fin (suc m)} {⊖_ : Fin (suc m) → Fin (suc m)}
  {𝟘 𝟙 : Fin (suc m)}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (tabulate)
open import Function.Base using (id)
open import Data.List.Properties using (length-tabulate)
open import Data.List.Relation.Unary.AllPairs.Properties using (tabulate⁺)
import Algebra.BinomialVanishing as BV
import Algebra.Polynomial.FiniteFieldBinomial as FFB
open import LinearAlgebra.FieldIntegral isField inverse using (integral)
open import LinearAlgebra.FiniteFieldFrobenius isField inverse 1≢0 using (frobenius)

finite-field-binomial-vanishing : BV.Vanishing (record { isCommutativeRing = isField }) (suc m)
finite-field-binomial-vanishing =
  FFB.binomial-vanishing-roots isField _≟_ 1≢0 integral (tabulate id) (length-tabulate id)
    (tabulate⁺ (λ ne → ne)) frobenius
