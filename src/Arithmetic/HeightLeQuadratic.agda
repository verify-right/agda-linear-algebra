{-# OPTIONS --safe --without-K #-}
-- A calculus of norm heights for families of elements of K = ℚ(√d), in integer form.
--
-- An element of K is a/D with a ∈ ℤ[√d] and D ≥ 1. Its norm is the rational N(a)/D² (`Nm`). For a family y of
-- such elements, `HeightLeK C y` is `HeightLe C (Nm ∘ y)` of `Arithmetic.HeightLeRational`: a multiplier
-- H = n/m ≠ 0 with p-adic bounds ‖H·N(y_q)‖_p ≤ p^{h_q} at every prime p = q + 2 and
-- A·∏_{q∈S} p^{h_q} ≤ C for every finite list S of distinct primes. By `Arithmetic.QuadraticNormProduct`, the p-part of
-- N(a) is the product of the local norms N𝔭^{v_𝔭(a)} over the primes 𝔭 above p, so this bounds the sum of the
-- local heights weighted by the residue degrees (the height of a over ℚ, multiplied by [K : ℚ] = 2).
-- Laws, from N(ab) = N(a)·N(b) (`Arithmetic.QuadraticIntegerNorm.norm-mul`):
--   `oneK`, `mulK`, `powK`, `prodK`, `monoK`, and `nonneg-of-oneK : HeightLeK C 1 → 1 ≤ C`, which is the
--   product formula for ℚ (`budget-valuation`) applied to the norm of the multiplier.
-- Source: grh-lean `New.HeightLe.{mono,mul,prod,pow,nonneg_of_one}`; Bombieri–Gubler, Heights in Diophantine Geometry,
-- §1.5 (heights over number fields; the height is invariant under the norm up to the degree).
module Arithmetic.HeightLeQuadratic where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _*_; _≤_; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_)
open import Data.Integer.Base as ℤ using (ℤ; +_) renaming (∣_∣ to ∣_∣ᶻ; _*_ to _*ᶻ_; _-_ to _-ᶻ_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.Nat.Solver using (module +-*-Solver)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; _+√_; _⊗_; norm; norm-mul)
open import Arithmetic.HeightLeRational as HR
  using (Q; _/_; _*ᵠ_; oneᵠ; Family; HeightLe; NormLe; _*ᵠᵐ_; oneᵠᵐ)
open HR.Q using (num; den) renaming (den-nz to den-nzQ)
open HR.HeightLe using (H; nonzero; A; arch; h; local; bound)
open +-*-Solver

-- a/D.
record K (d : ℤ) : Set where
  constructor _÷_
  field
    elt : Z[√ d ]
    denom : ℕ
    {{denom-nz}} : NonZero denom
open K

_*ᴷ_ : ∀ {d} → K d → K d → K d
(a ÷ D) *ᴷ (b ÷ D′) = _÷_ (a ⊗ b) (D * D′) {{NP.m*n≢0 D D′}}

oneᴷ : ∀ {d} → K d
oneᴷ = ((+ 1) +√ (+ 0)) ÷ 1

_^ᴷ_ : ∀ {d} → K d → ℕ → K d
z ^ᴷ zero = oneᴷ
z ^ᴷ suc n = z *ᴷ (z ^ᴷ n)

-- The norm N(a)/D².
Nm : ∀ {d} → K d → Q
Nm (a ÷ D) = _/_ (norm a) (D * D) {{NP.m*n≢0 D D}}

FamilyK : ℤ → Set
FamilyK d = ℕ → K d

HeightLeK : ∀ {d} → ℕ → FamilyK d → Set
HeightLeK C y = HeightLe C (λ q → Nm (y q))

private
  -- HeightLe depends on the family only through numerators and denominators.
  retarget : ∀ {C} {y z : Family} → (∀ q → num (y q) ≡ num (z q)) → (∀ q → den (y q) ≡ den (z q)) →
    HeightLe C y → HeightLe C z
  retarget {y = y} {z} en ed X = record
    { H = H X ; nonzero = nonzero X ; A = A X ; arch = arch X ; h = h X
    ; local = λ q pp → P.subst₂ (λ n m → ∀ k → base q ^′ k ∣ m → base q ^′ k ∣ base q ^′ h X q * ∣ n ∣ᶻ)
        (P.cong (num (H X) *ᶻ_) (en q)) (P.cong (den (H X) *_) (ed q)) (local X q pp)
    ; bound = bound X }
    where _^′_ = ℕ._^_

  swap : ∀ a b c d → (a * b) * (c * d) ≡ (a * c) * (b * d)
  swap = solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl

  norm-one : ∀ d → + 1 *ᶻ + 1 -ᶻ d *ᶻ (+ 0 *ᶻ + 0) ≡ + 1
  norm-one = solve-∀

oneK : ∀ {d} → HeightLeK {d} 1 (λ _ → oneᴷ)
oneK {d} = retarget (λ _ → P.sym (norm-one d)) (λ _ → refl) HR.one

mulK : ∀ {d C C′} {y y′ : FamilyK d} → HeightLeK C y → HeightLeK C′ y′ →
  HeightLeK (C * C′) (λ q → y q *ᴷ y′ q)
mulK {d} {y = y} {y′} X Y = retarget
  (λ q → P.sym (norm-mul d (elt (y q)) (elt (y′ q))))
  (λ q → swap (denom (y q)) (denom (y q)) (denom (y′ q)) (denom (y′ q)))
  (HR.mul X Y)

powK : ∀ {d C} {y : FamilyK d} → HeightLeK C y → ∀ n → HeightLeK (C ℕ.^ n) (λ q → y q ^ᴷ n)
powK {d} X zero = oneK {d}
powK {d} {C} {y} X (suc n) = mulK {d} {C} {C ℕ.^ n} {y} {λ q → y q ^ᴷ n} X (powK X n)

prodK : ∀ {d} {I : Set} (xs : List I) (C : I → ℕ) (y : I → FamilyK d) → (∀ i → HeightLeK (C i) (y i)) →
  HeightLeK (foldr _*_ 1 (map C xs)) (λ q → foldr _*ᴷ_ oneᴷ (map (λ i → y i q) xs))
prodK {d} [] C y X = oneK {d}
prodK {d} (i ∷ xs) C y X =
  mulK {d} {C i} {foldr _*_ 1 (map C xs)} {y i} {λ q → foldr _*ᴷ_ oneᴷ (map (λ j → y j q) xs)} (X i) (prodK xs C y X)

monoK : ∀ {d C C′} {y y′ : FamilyK d} → HeightLeK C y → C ≤ C′ → NormLe (λ q → Nm (y q)) (λ q → Nm (y′ q)) →
  HeightLeK C′ y′
monoK = HR.mono

-- The constant 1 has height at least 1: the product formula.
nonneg-of-oneK : ∀ {d C} → HeightLeK {d} C (λ _ → oneᴷ) → 1 ≤ C
nonneg-of-oneK {d} X = HR.nonneg-of-one (retarget (λ _ → norm-one d) (λ _ → refl) X)
