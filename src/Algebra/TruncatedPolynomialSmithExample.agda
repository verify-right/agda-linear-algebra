{-# OPTIONS --safe --without-K #-}
-- Relative position of two lattices over R = F₂[t]/(t³), computed by the chain-ring Smith form.
--
-- Elements of R are a₀ + a₁t + a₂t² with aᵢ ∈ F₂, encoded as the number a₀ + 2a₁ + 4a₂ in Fin 8, with the
-- operation tables written out (`table`) and the ring laws decided by exhaustive evaluation. The ideals of R are
-- the chain 0 ⊂ (t²) ⊂ (t) ⊂ R, so `Algebra.ChainSmith` applies. The columns of a matrix M span a lattice Λ′ in R²
-- against the standard lattice Λ = R²; the diagonal of the Smith form of M is the relative position of the pair
-- (the elementary divisors t^{eᵢ}). Here M = [[t, t²], [0, t]]: the entry t is a minimal entry, and the computed
-- first pivot is t = 2 with zero off-diagonal entries.
-- Scope: this is the relative position of a given pair by algorithm; uniqueness of the exponents and the
-- identification with the length of the quotient module are not proved here.
module Algebra.TruncatedPolynomialSmithExample where

open import Data.Nat.Base using (ℕ) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
open import Data.Nat.DivMod using (_mod_; _/_; _%_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
import Data.Nat.Base as ℕ
open import Data.Fin using (#_)
open import Data.Fin.Properties using (_≟_; all?; any?)
open import Data.Product.Base using (∃; _,_)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary.Decidable using (from-yes; Dec; _⊎?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Ring.FiniteTable

-- bit k x is the coefficient of tᵏ (k = 0, 1, 2)
bit : ℕ → Fin 8 → ℕ
bit 0 x = toℕ x % 2
bit 1 x = (toℕ x / 2) % 2
bit _ x = (toℕ x / 4) % 2

enc : ℕ → ℕ → ℕ → Fin 8
enc a b c = (a % 2 +ₙ 2 *ₙ (b % 2) +ₙ 4 *ₙ (c % 2)) mod 8

table : Table 8
table = record
  { _+_ = λ x y → enc (bit 0 x +ₙ bit 0 y) (bit 1 x +ₙ bit 1 y) (bit 2 x +ₙ bit 2 y)
  ; _*_ = λ x y → enc (bit 0 x *ₙ bit 0 y)
                      (bit 0 x *ₙ bit 1 y +ₙ bit 1 x *ₙ bit 0 y)
                      (bit 0 x *ₙ bit 2 y +ₙ bit 1 x *ₙ bit 1 y +ₙ bit 2 x *ₙ bit 0 y)
  ; -_ = λ x → x
  ; 0# = # 0
  ; 1# = # 1
  }

R : CommutativeRing _ _
R = ring table (from-yes (laws? table))

open CommutativeRing R using (_≈_; _*_; 0#)

zero?ᴿ : ∀ x → Dec (x ≈ 0#)
zero?ᴿ x = x ≟ 0#

totalᴿ : ∀ a b → (∃ λ x → b ≈ a * x) ⊎ (∃ λ x → a ≈ b * x)
totalᴿ = from-yes (all? (λ a → all? (λ b → any? (λ x → b ≟ a * x) ⊎? any? (λ x → a ≟ b * x)))) |> unpack
  where
  open import Function.Base using (_|>_)
  unpack : (∀ a → ∀ b → _) → ∀ a b → _
  unpack h a b = h a b

open import Algebra.ChainSmith R zero?ᴿ totalᴿ
open import Algebra.SmithShape R using (Result)
open import Matrix.Base (CommutativeRing.semiring R)

-- M = [[t, t²], [0, t]] with t = 2 and t² = 4.
M : Matrix 2 2
M zero zero = # 2
M zero (suc zero) = # 4
M (suc zero) zero = # 0
M (suc zero) (suc zero) = # 2

first-pivot : Result.D (smith M) zero zero ≡ # 2
first-pivot = refl

off-diagonal : Result.D (smith M) zero (suc zero) ≡ # 0
off-diagonal = refl

second-pivot : Result.D (smith M) (suc zero) (suc zero) ≡ # 2
second-pivot = refl
