{-# OPTIONS --safe --without-K #-}
-- Freyd kernel over ℤ: the map times2 : ℤ/6 → ℤ/4 (x ↦ 2x).
-- Its kernel is {0, 2, 4} ≅ ℤ/3. The computed presentation has generators g₁, g₂ with relations
-- g₁ = 0 and 3·g₂ = 0 (plus a zero relation), and the inclusion sends g₁ ↦ 0, g₂ ↦ 2.
module Freyd.IntegerExample where

open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Algebra.Bundles
open import Freyd.Kernel ZP.+-*-commutativeRing using (kernel)
open import Freyd.Presentation (Algebra.Bundles.CommutativeRing.semiring ZP.+-*-commutativeRing) using (Obj; obj; Map; map)
open import Integer.WeakKernel using (integerWeakKernel)

Z6 Z4 : Obj
Z6 = obj 1 1 (λ _ _ → + 6)
Z4 = obj 1 1 (λ _ _ → + 4)

-- datum 2; respects: 6·2 = 3·4.
times2 : Map Z6 Z4
times2 = map (λ _ _ → + 2) (λ _ _ → + 3) (λ _ _ → refl)

K = kernel integerWeakKernel times2


open import Data.Vec.Base using (Vec; tabulate; []; _∷_)
open import Freyd.Kernel ZP.+-*-commutativeRing using (inclusion)

kernel-relations : tabulate (λ r → tabulate (λ g → Obj.ρ K r g))
  ≡ (+ 0 ∷ + 0 ∷ []) ∷ (+ 1 ∷ + 0 ∷ []) ∷ (+ 0 ∷ + 3 ∷ []) ∷ []
kernel-relations = refl

kernel-inclusion : tabulate (λ r → tabulate (λ g → Map.datum (inclusion integerWeakKernel times2) r g))
  ≡ (+ 0 ∷ []) ∷ (+ 2 ∷ []) ∷ []
kernel-inclusion = refl

-- The subgroups 2ℤ and 3ℤ intersect in 6ℤ and generate ℤ.
open import Freyd.SecondIsomorphism ZP.+-*-commutativeRing using (module Quotients)

private
  twice thrice : Fin 1 → Fin 1 → ℤ
  twice _ _ = + 2
  thrice _ _ = + 3
  module QuotientExample = Quotients integerWeakKernel twice thrice

intersection-quotient-relations : tabulate (λ r → tabulate (λ g → Obj.ρ QuotientExample.left r g))
  ≡ (+ 0 ∷ []) ∷ (+ 3 ∷ []) ∷ []
intersection-quotient-relations = refl

quotient-inclusion : tabulate (λ r → tabulate (λ g → Map.datum QuotientExample.forward r g))
  ≡ (+ 1 ∷ + 0 ∷ []) ∷ []
quotient-inclusion = refl

quotient-projection : tabulate (λ r → tabulate (λ g → Map.datum QuotientExample.backward r g))
  ≡ (+ 1 ∷ []) ∷ (+ 0 ∷ []) ∷ []
quotient-projection = refl
