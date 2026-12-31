{-# OPTIONS --safe --without-K #-}
-- Field extensions F_{q^n} of a finite field F_q on Fin q, with the irreducible polynomial of each
-- degree supplied by Gauss-type existence instead of as an input.
--
-- Let F be a field on Fin q. For every k, `monic-irreducible-exists` of
-- `Algebra.Polynomial.MonicGauss` gives a monic irreducible f of degree suc k over F (the
-- irreducibility witness is `MonogenicField.Irreducible`). Then `FiniteFieldTower.Tower f k` gives
-- the field F[X]/(f) on Fin (q^(suc k)), its Frobenius and embedding of F.
--
-- The base field is given as parameters; the existence proof is instantiated at A = Fin q with
-- to = from = id. The existence of an irreducible of every degree is the counting identity of
-- Gauss, proved in `Algebra.Polynomial.MonicGauss`.
--
-- References: Lidl and Niederreiter, Finite Fields, 2nd ed., Theorem 1.86 (F[X]/(f) is a field with
-- q^n elements) and Theorem 3.25 (monic irreducibles of every degree).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (∃; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)

module LinearAlgebra.FiniteFieldMonicTower {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.MonicGauss isFieldF _≟_ inverseF 1≢0F {q = q} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (monic-irreducible-exists)
import LinearAlgebra.FiniteFieldTower isFieldF inverseF 1≢0F as FFT

-- The field F_{q^(suc k)} = F_q[X]/(f) for the monic irreducible f of degree suc k found above.
module Ext (k : ℕ) = FFT.Tower _ k (proj₂ (monic-irreducible-exists k))
  using (isField; inverse; nontrivial; embed; embed-injective; embed-fixed; embed-add; embed-mul; embed-one;
    embed-zero; frobenius-qⁿ; frob-permutation)
