{-# OPTIONS --safe --without-K #-}
-- Invertibility does not imply descent.
--
-- Over 𝔽₄ with σ(x) = x² (the Frobenius, of order 2), the matrix
--   A = [[0, 1], [ω, 0]]
-- is invertible — A·A = ω·I and ω is a unit, so A⁻¹ = ω⁻¹·A — yet
--   A · σ(A) = [[ω², 0], [0, ω]] ≠ I                      (`not-cocycle`),
-- so the semilinear map F_A(x) = A·σ(x) has F_A² ≠ id (`no-descent`) and
-- the descent data of `Semilinear.Cocycle` does not exist for it.
--
-- For 1 × 1 matrices over 𝔽₄ no such example exists: the norm
-- x·σ(x) = x³ = 1 for every x ≠ 0, which is Hilbert 90 for 𝔽₄/𝔽₂. The
-- obstruction is therefore genuinely a matter of size, not of units.
module Semilinear.CocycleF4 where

open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Algebra.F4

F4 : CommutativeRing _ _
F4 = record { isCommutativeRing = isField₄ }

-- The Frobenius x ↦ x² of 𝔽₄.
frob : K → K
frob x = x *₄ x

frob-hom : IsRingHomomorphism (CommutativeRing.rawRing F4) (CommutativeRing.rawRing F4) frob
frob-hom = record
  { isSemiringHomomorphism = record
    { isNearSemiringHomomorphism = record
      { +-isMonoidHomomorphism = record
        { isMagmaHomomorphism = record { isRelHomomorphism = record { cong = cong frob }
                                       ; homo = law2 (λ x y → frob (x +₄ y)) (λ x y → frob x +₄ frob y) }
        ; ε-homo = refl }
      ; *-homo = law2 (λ x y → frob (x *₄ y)) (λ x y → frob x *₄ frob y) }
    ; 1#-homo = refl }
  ; -‿homo = law1 (λ x → frob (-₄ x)) (λ x → -₄ frob x) }

-- The Frobenius has order two.
frob-period : ∀ x → frob (frob x) ≡ x
frob-period = law1 (λ x → frob (frob x)) (λ x → x)

open import Matrix.Base (CommutativeRing.semiring F4) using (Matrix; _·_; I; _≋_)
open import Semilinear.Matrix F4 frob frob-hom using (σM; pow; iterateF; apply)
open import Semilinear.Cocycle F4 frob frob-hom using (cocycle)

-- A = [[0, 1], [ω, 0]].
A : Matrix 2 2
A zero zero = k0
A zero (suc _) = k1
A (suc _) zero = kω
A (suc _) (suc _) = k0

-- A is invertible: A · (ω⁻¹ · A) = I, with ω⁻¹ = ω + 1.
A⁻¹ : Matrix 2 2
A⁻¹ i j = kω+1 *₄ A i j

invertible : A · A⁻¹ ≋ I
invertible zero zero = refl
invertible zero (suc zero) = refl
invertible (suc zero) zero = refl
invertible (suc zero) (suc zero) = refl

-- But the cocycle condition fails: (A · σ(A)) 0 0 = ω² ≠ 1.
not-cocycle : pow A 2 zero zero ≡ kω+1
not-cocycle = refl

no-cocycle : ¬ (pow A 2 ≋ I)
no-cocycle e with e zero zero
... | ()

-- Hence F_A² is not the identity, by `Semilinear.Cocycle.cocycle`.
no-descent : ¬ (∀ (x : Matrix 2 2) → iterateF A 2 x ≋ x)
no-descent h = no-cocycle (cocycle 2 frob-period A h)

entry-01 : pow A 2 zero (suc zero) ≡ k0
entry-01 = refl

entry-10 : pow A 2 (suc zero) zero ≡ k0
entry-10 = refl

entry-11 : pow A 2 (suc zero) (suc zero) ≡ kω
entry-11 = refl
