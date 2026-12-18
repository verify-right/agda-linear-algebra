{-# OPTIONS --safe --without-K #-}
-- Sums over the nonzero vectors of 𝔽_qⁿ: Σ_v g v = g 0 + Σ_{v ≠ 0} g v.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.NonzeroVectors {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (ℕ; suc; _+_; _^_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Data.List.Base using (List; filterᵇ; length)
open import Data.Vec.Base using (replicate)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (does)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (V; space; size-space)
open import Probability.FixedWeight using (total; total-+; total-cong)
open import Probability.ListTotals using (total-filterᵇ)
import Probability.Finite as PF
open import Probability.Finite using (total-one)
open CommutativeRing Field using (0#)

module _ (n : ℕ) where
  Vs : List (V n)
  Vs = PF.Finite.elements (space n)

  zeroV : V n
  zeroV = replicate n 0#

  isZero : V n → Bool
  isZero v = does (PF.Finite._≟_ (space n) zeroV v)

  -- The nonzero vectors.
  Z : List (V n)
  Z = filterᵇ (λ v → not (isZero v)) Vs

  total-nonzero : ∀ (g : V n → ℕ) → total g Vs ≡ g zeroV + total g Z
  total-nonzero g = trans (total-cong split Vs)
    (trans (total-+ (λ v → if isZero v then g v else 0) (λ v → if not (isZero v) then g v else 0) Vs)
      (cong₂ _+_ (PF.Finite.pick (space n) g (λ e → cong g e) zeroV) (sym (total-filterᵇ (λ v → not (isZero v)) g Vs))))
    where
    open import Relation.Binary.PropositionalEquality using (cong₂)
    split : ∀ v → g v ≡ (if isZero v then g v else 0) + (if not (isZero v) then g v else 0)
    split v with isZero v
    ... | true = sym (NP.+-identityʳ (g v))
    ... | false = refl

  -- 1 + (number of nonzero vectors) = qⁿ.
  nonzero-count : suc (length Z) ≡ q ^ n
  nonzero-count = trans (cong suc (sym (total-one Z)))
    (trans (sym (total-nonzero (λ _ → 1))) (trans (PF.Finite.sum-one (space n)) (size-space n)))
