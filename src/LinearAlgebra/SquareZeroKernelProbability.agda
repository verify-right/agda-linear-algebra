{-# OPTIONS --safe --without-K #-}
-- Rational form of the random-kernel bound (atg_11 §6).
--
-- For X uniform on the square-zero matrices S of rank L, with Bd the nonzero vectors of weight ≤ t,
--   Pr[X·v = 0 for some v ∈ Bd] = #bad / #S  ≤  (Σ_{w=1}^t C(M,w)(q−1)^w)(q^{M−L} − 1) / (q^M − 1)      (`random-kernel-probability`).
-- It is the cross-multiplied inequality of `SquareZeroKernelWeight.random-kernel-bound-weight` read in ℚᵘ,
-- where `p ≤ r` means `↥p · ↧r ≤ ↥r · ↧p`; the denominators #S and q^M − 1 are positive by hypothesis
-- (`SquareZeroNonempty.sizeS-pos` supplies the first).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SquareZeroKernelProbability {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (suc; _*_)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (+_)
import Data.Integer.Properties as ZP
open import Data.Rational.Unnormalised.Base using (ℚᵘ; mkℚᵘ; _≤_; *≤*)
open import Data.List.Base using (length)
open import Relation.Binary.PropositionalEquality using (subst; sym; trans; cong; refl; _≡_)
open import LinearAlgebra.SquareZeroKernelBound isField inverse nontrivial using (badCount; kappa; sizeS)
open import LinearAlgebra.SquareZeroKernelWeight isField inverse nontrivial using (ball; ballSum; random-kernel-bound-weight)
open import LinearAlgebra.NonzeroVectors isField inverse nontrivial using (Z)

random-kernel-probability : ∀ m L t s z →
  sizeS m L ≡ suc s → length (Z (suc m)) ≡ suc z →
  mkℚᵘ (+ badCount m L (ball t)) s ≤ mkℚᵘ (+ (ballSum (suc m) t * kappa m L)) z
random-kernel-probability m L t s z hS hZ = *≤* (subst₂ ℤ._≤_ (sym (ZP.pos-distrib-* (badCount m L (ball t)) (suc z))) (sym (ZP.pos-distrib-* (ballSum (suc m) t * kappa m L) (suc s))) (ℤ.+≤+ goal))
  where
  subst₂ : ∀ {A : Set} (R : A → A → Set) {a a′ b b′} → a ≡ a′ → b ≡ b′ → R a b → R a′ b′
  subst₂ R refl refl r = r
  goal : badCount m L (ball t) * suc z ℕ.≤ (ballSum (suc m) t * kappa m L) * suc s
  eq : ballSum (suc m) t * (kappa m L * sizeS m L) ≡ (ballSum (suc m) t * kappa m L) * suc s
  eq = trans (cong (λ w → ballSum (suc m) t * (kappa m L * w)) hS) (sym (NP.*-assoc (ballSum (suc m) t) (kappa m L) (suc s)))
  goal = subst (λ w → badCount m L (ball t) * suc z ℕ.≤ w) eq
    (subst (λ w → badCount m L (ball t) * w ℕ.≤ ballSum (suc m) t * (kappa m L * sizeS m L)) hZ (random-kernel-bound-weight m L t))
