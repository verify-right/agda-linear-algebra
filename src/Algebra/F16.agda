{-# OPTIONS --safe --without-K #-}
-- The field 𝔽₁₆ = 𝔽₂(α), α⁴ = α + 1, on Fin 16 by a₀ + a₁α + a₂α² + a₃α³ ↦ a₀ + 2a₁ + 4a₂ + 8a₃.
-- Addition is bitwise xor; multiplication is Horner's rule with multiplication by α
-- (shift, then reduce by α⁴ = α + 1).  The field laws are decided by exhaustive
-- evaluation (`law1`–`law3`, as in `Algebra.F4`).
module Algebra.F16 where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _∸_)
open import Data.Nat.DivMod using (_/_; _%_; _mod_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Fin using (#_)
open import Data.Vec.Base using (Vec; _∷_; []; lookup)
open import Data.Fin.Properties using (_≟_; all?)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Nat.Properties using (_≤?_)
open import Relation.Nullary using (does)
open import Data.Product.Base using (_,_; ∃)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (True; toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong₂; isEquivalence)
open import Algebra.Structures using (IsCommutativeRing)

K : Set
K = Fin 16

private
  xr : ℕ → ℕ → ℕ → ℕ
  xr zero a b = 0
  xr (suc k) a b = ((a % 2 ℕ.+ b % 2) % 2) ℕ.+ 2 ℕ.* xr k (a / 2) (b / 2)

  mulα : ℕ → ℕ
  mulα x = if does (8 ≤? x) then xr 4 (2 ℕ.* x ∸ 16) 3 else 2 ℕ.* x

  sel : Bool → ℕ → ℕ
  sel t a = if t then a else 0

  odd? : ℕ → Bool
  odd? b = does (b % 2 ≟ℕ 1)
    where open import Data.Nat.Properties using () renaming (_≟_ to _≟ℕ_)

  mulℕ : ℕ → ℕ → ℕ
  mulℕ a b = step (odd? b) (step (odd? (b / 2)) (step (odd? (b / 4)) (step (odd? (b / 8)) 0)))
    where step : Bool → ℕ → ℕ
          step t r = xr 4 (mulα r) (sel t a)

k0 k1 α : K
k0 = zero
k1 = suc zero
α = suc (suc zero)

infixl 6 _+₁₆_
infixl 7 _*₁₆_
_+₁₆_ _*₁₆_ : K → K → K
-- clauses for 0 and 1 first, so that sums and products with these constants reduce on a variable
addTable : Vec (Vec K 16) 16
addTable =
  ( (# 0) ∷ (# 1) ∷ (# 2) ∷ (# 3) ∷ (# 4) ∷ (# 5) ∷ (# 6) ∷ (# 7) ∷ (# 8) ∷ (# 9) ∷ (# 10) ∷ (# 11) ∷ (# 12) ∷ (# 13) ∷ (# 14) ∷ (# 15) ∷ [] ) ∷
  ( (# 1) ∷ (# 0) ∷ (# 3) ∷ (# 2) ∷ (# 5) ∷ (# 4) ∷ (# 7) ∷ (# 6) ∷ (# 9) ∷ (# 8) ∷ (# 11) ∷ (# 10) ∷ (# 13) ∷ (# 12) ∷ (# 15) ∷ (# 14) ∷ [] ) ∷
  ( (# 2) ∷ (# 3) ∷ (# 0) ∷ (# 1) ∷ (# 6) ∷ (# 7) ∷ (# 4) ∷ (# 5) ∷ (# 10) ∷ (# 11) ∷ (# 8) ∷ (# 9) ∷ (# 14) ∷ (# 15) ∷ (# 12) ∷ (# 13) ∷ [] ) ∷
  ( (# 3) ∷ (# 2) ∷ (# 1) ∷ (# 0) ∷ (# 7) ∷ (# 6) ∷ (# 5) ∷ (# 4) ∷ (# 11) ∷ (# 10) ∷ (# 9) ∷ (# 8) ∷ (# 15) ∷ (# 14) ∷ (# 13) ∷ (# 12) ∷ [] ) ∷
  ( (# 4) ∷ (# 5) ∷ (# 6) ∷ (# 7) ∷ (# 0) ∷ (# 1) ∷ (# 2) ∷ (# 3) ∷ (# 12) ∷ (# 13) ∷ (# 14) ∷ (# 15) ∷ (# 8) ∷ (# 9) ∷ (# 10) ∷ (# 11) ∷ [] ) ∷
  ( (# 5) ∷ (# 4) ∷ (# 7) ∷ (# 6) ∷ (# 1) ∷ (# 0) ∷ (# 3) ∷ (# 2) ∷ (# 13) ∷ (# 12) ∷ (# 15) ∷ (# 14) ∷ (# 9) ∷ (# 8) ∷ (# 11) ∷ (# 10) ∷ [] ) ∷
  ( (# 6) ∷ (# 7) ∷ (# 4) ∷ (# 5) ∷ (# 2) ∷ (# 3) ∷ (# 0) ∷ (# 1) ∷ (# 14) ∷ (# 15) ∷ (# 12) ∷ (# 13) ∷ (# 10) ∷ (# 11) ∷ (# 8) ∷ (# 9) ∷ [] ) ∷
  ( (# 7) ∷ (# 6) ∷ (# 5) ∷ (# 4) ∷ (# 3) ∷ (# 2) ∷ (# 1) ∷ (# 0) ∷ (# 15) ∷ (# 14) ∷ (# 13) ∷ (# 12) ∷ (# 11) ∷ (# 10) ∷ (# 9) ∷ (# 8) ∷ [] ) ∷
  ( (# 8) ∷ (# 9) ∷ (# 10) ∷ (# 11) ∷ (# 12) ∷ (# 13) ∷ (# 14) ∷ (# 15) ∷ (# 0) ∷ (# 1) ∷ (# 2) ∷ (# 3) ∷ (# 4) ∷ (# 5) ∷ (# 6) ∷ (# 7) ∷ [] ) ∷
  ( (# 9) ∷ (# 8) ∷ (# 11) ∷ (# 10) ∷ (# 13) ∷ (# 12) ∷ (# 15) ∷ (# 14) ∷ (# 1) ∷ (# 0) ∷ (# 3) ∷ (# 2) ∷ (# 5) ∷ (# 4) ∷ (# 7) ∷ (# 6) ∷ [] ) ∷
  ( (# 10) ∷ (# 11) ∷ (# 8) ∷ (# 9) ∷ (# 14) ∷ (# 15) ∷ (# 12) ∷ (# 13) ∷ (# 2) ∷ (# 3) ∷ (# 0) ∷ (# 1) ∷ (# 6) ∷ (# 7) ∷ (# 4) ∷ (# 5) ∷ [] ) ∷
  ( (# 11) ∷ (# 10) ∷ (# 9) ∷ (# 8) ∷ (# 15) ∷ (# 14) ∷ (# 13) ∷ (# 12) ∷ (# 3) ∷ (# 2) ∷ (# 1) ∷ (# 0) ∷ (# 7) ∷ (# 6) ∷ (# 5) ∷ (# 4) ∷ [] ) ∷
  ( (# 12) ∷ (# 13) ∷ (# 14) ∷ (# 15) ∷ (# 8) ∷ (# 9) ∷ (# 10) ∷ (# 11) ∷ (# 4) ∷ (# 5) ∷ (# 6) ∷ (# 7) ∷ (# 0) ∷ (# 1) ∷ (# 2) ∷ (# 3) ∷ [] ) ∷
  ( (# 13) ∷ (# 12) ∷ (# 15) ∷ (# 14) ∷ (# 9) ∷ (# 8) ∷ (# 11) ∷ (# 10) ∷ (# 5) ∷ (# 4) ∷ (# 7) ∷ (# 6) ∷ (# 1) ∷ (# 0) ∷ (# 3) ∷ (# 2) ∷ [] ) ∷
  ( (# 14) ∷ (# 15) ∷ (# 12) ∷ (# 13) ∷ (# 10) ∷ (# 11) ∷ (# 8) ∷ (# 9) ∷ (# 6) ∷ (# 7) ∷ (# 4) ∷ (# 5) ∷ (# 2) ∷ (# 3) ∷ (# 0) ∷ (# 1) ∷ [] ) ∷
  ( (# 15) ∷ (# 14) ∷ (# 13) ∷ (# 12) ∷ (# 11) ∷ (# 10) ∷ (# 9) ∷ (# 8) ∷ (# 7) ∷ (# 6) ∷ (# 5) ∷ (# 4) ∷ (# 3) ∷ (# 2) ∷ (# 1) ∷ (# 0) ∷ [] ) ∷ []

x +₁₆ y = lookup (lookup addTable x) y

mulTable : Vec (Vec K 16) 16
mulTable =
  ( (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ (# 0) ∷ [] ) ∷
  ( (# 0) ∷ (# 1) ∷ (# 2) ∷ (# 3) ∷ (# 4) ∷ (# 5) ∷ (# 6) ∷ (# 7) ∷ (# 8) ∷ (# 9) ∷ (# 10) ∷ (# 11) ∷ (# 12) ∷ (# 13) ∷ (# 14) ∷ (# 15) ∷ [] ) ∷
  ( (# 0) ∷ (# 2) ∷ (# 4) ∷ (# 6) ∷ (# 8) ∷ (# 10) ∷ (# 12) ∷ (# 14) ∷ (# 3) ∷ (# 1) ∷ (# 7) ∷ (# 5) ∷ (# 11) ∷ (# 9) ∷ (# 15) ∷ (# 13) ∷ [] ) ∷
  ( (# 0) ∷ (# 3) ∷ (# 6) ∷ (# 5) ∷ (# 12) ∷ (# 15) ∷ (# 10) ∷ (# 9) ∷ (# 11) ∷ (# 8) ∷ (# 13) ∷ (# 14) ∷ (# 7) ∷ (# 4) ∷ (# 1) ∷ (# 2) ∷ [] ) ∷
  ( (# 0) ∷ (# 4) ∷ (# 8) ∷ (# 12) ∷ (# 3) ∷ (# 7) ∷ (# 11) ∷ (# 15) ∷ (# 6) ∷ (# 2) ∷ (# 14) ∷ (# 10) ∷ (# 5) ∷ (# 1) ∷ (# 13) ∷ (# 9) ∷ [] ) ∷
  ( (# 0) ∷ (# 5) ∷ (# 10) ∷ (# 15) ∷ (# 7) ∷ (# 2) ∷ (# 13) ∷ (# 8) ∷ (# 14) ∷ (# 11) ∷ (# 4) ∷ (# 1) ∷ (# 9) ∷ (# 12) ∷ (# 3) ∷ (# 6) ∷ [] ) ∷
  ( (# 0) ∷ (# 6) ∷ (# 12) ∷ (# 10) ∷ (# 11) ∷ (# 13) ∷ (# 7) ∷ (# 1) ∷ (# 5) ∷ (# 3) ∷ (# 9) ∷ (# 15) ∷ (# 14) ∷ (# 8) ∷ (# 2) ∷ (# 4) ∷ [] ) ∷
  ( (# 0) ∷ (# 7) ∷ (# 14) ∷ (# 9) ∷ (# 15) ∷ (# 8) ∷ (# 1) ∷ (# 6) ∷ (# 13) ∷ (# 10) ∷ (# 3) ∷ (# 4) ∷ (# 2) ∷ (# 5) ∷ (# 12) ∷ (# 11) ∷ [] ) ∷
  ( (# 0) ∷ (# 8) ∷ (# 3) ∷ (# 11) ∷ (# 6) ∷ (# 14) ∷ (# 5) ∷ (# 13) ∷ (# 12) ∷ (# 4) ∷ (# 15) ∷ (# 7) ∷ (# 10) ∷ (# 2) ∷ (# 9) ∷ (# 1) ∷ [] ) ∷
  ( (# 0) ∷ (# 9) ∷ (# 1) ∷ (# 8) ∷ (# 2) ∷ (# 11) ∷ (# 3) ∷ (# 10) ∷ (# 4) ∷ (# 13) ∷ (# 5) ∷ (# 12) ∷ (# 6) ∷ (# 15) ∷ (# 7) ∷ (# 14) ∷ [] ) ∷
  ( (# 0) ∷ (# 10) ∷ (# 7) ∷ (# 13) ∷ (# 14) ∷ (# 4) ∷ (# 9) ∷ (# 3) ∷ (# 15) ∷ (# 5) ∷ (# 8) ∷ (# 2) ∷ (# 1) ∷ (# 11) ∷ (# 6) ∷ (# 12) ∷ [] ) ∷
  ( (# 0) ∷ (# 11) ∷ (# 5) ∷ (# 14) ∷ (# 10) ∷ (# 1) ∷ (# 15) ∷ (# 4) ∷ (# 7) ∷ (# 12) ∷ (# 2) ∷ (# 9) ∷ (# 13) ∷ (# 6) ∷ (# 8) ∷ (# 3) ∷ [] ) ∷
  ( (# 0) ∷ (# 12) ∷ (# 11) ∷ (# 7) ∷ (# 5) ∷ (# 9) ∷ (# 14) ∷ (# 2) ∷ (# 10) ∷ (# 6) ∷ (# 1) ∷ (# 13) ∷ (# 15) ∷ (# 3) ∷ (# 4) ∷ (# 8) ∷ [] ) ∷
  ( (# 0) ∷ (# 13) ∷ (# 9) ∷ (# 4) ∷ (# 1) ∷ (# 12) ∷ (# 8) ∷ (# 5) ∷ (# 2) ∷ (# 15) ∷ (# 11) ∷ (# 6) ∷ (# 3) ∷ (# 14) ∷ (# 10) ∷ (# 7) ∷ [] ) ∷
  ( (# 0) ∷ (# 14) ∷ (# 15) ∷ (# 1) ∷ (# 13) ∷ (# 3) ∷ (# 2) ∷ (# 12) ∷ (# 9) ∷ (# 7) ∷ (# 6) ∷ (# 8) ∷ (# 4) ∷ (# 10) ∷ (# 11) ∷ (# 5) ∷ [] ) ∷
  ( (# 0) ∷ (# 15) ∷ (# 13) ∷ (# 2) ∷ (# 9) ∷ (# 6) ∷ (# 4) ∷ (# 11) ∷ (# 1) ∷ (# 14) ∷ (# 12) ∷ (# 3) ∷ (# 8) ∷ (# 7) ∷ (# 5) ∷ (# 10) ∷ [] ) ∷ []

x *₁₆ y = lookup (lookup mulTable x) y

-₁₆_ : K → K
-₁₆ x = x

law1 : (f g : K → K) → {True (all? λ x → f x ≟ g x)} → ∀ x → f x ≡ g x
law1 f g {w} = toWitness w
law2 : (f g : K → K → K) → {True (all? λ x → all? λ y → f x y ≟ g x y)} → ∀ x y → f x y ≡ g x y
law2 f g {w} = toWitness w
law3 : (f g : K → K → K → K) → {True (all? λ x → all? λ y → all? λ z → f x y z ≟ g x y z)}
  → ∀ x y z → f x y z ≡ g x y z
law3 f g {w} = toWitness w

isField₁₆ : IsCommutativeRing _≡_ _+₁₆_ _*₁₆_ -₁₆_ k0 k1
isField₁₆ = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record { isMagma = record { isEquivalence = isEquivalence ; ∙-cong = cong₂ _+₁₆_ }
                                 ; assoc = law3 (λ x y z → (x +₁₆ y) +₁₆ z) (λ x y z → x +₁₆ (y +₁₆ z)) }
          ; identity = law1 (λ x → k0 +₁₆ x) (λ x → x) , law1 (λ x → x +₁₆ k0) (λ x → x) }
        ; inverse = law1 (λ x → x +₁₆ x) (λ _ → k0) , law1 (λ x → x +₁₆ x) (λ _ → k0)
        ; ⁻¹-cong = λ { refl → refl } }
      ; comm = law2 _+₁₆_ (λ x y → y +₁₆ x) }
    ; *-cong = cong₂ _*₁₆_
    ; *-assoc = law3 (λ x y z → (x *₁₆ y) *₁₆ z) (λ x y z → x *₁₆ (y *₁₆ z))
    ; *-identity = law1 (λ x → k1 *₁₆ x) (λ x → x) , law1 (λ x → x *₁₆ k1) (λ x → x)
    ; distrib = law3 (λ x y z → x *₁₆ (y +₁₆ z)) (λ x y z → x *₁₆ y +₁₆ x *₁₆ z)
              , law3 (λ x y z → (y +₁₆ z) *₁₆ x) (λ x y z → y *₁₆ x +₁₆ z *₁₆ x) }
  ; *-comm = law2 _*₁₆_ (λ x y → y *₁₆ x) }

-- every nonzero element has an inverse (found by finite search)
inverse₁₆ : ∀ x → x ≢ k0 → ∃ λ y → x *₁₆ y ≡ k1
inverse₁₆ x ne = go (table x)
  where
  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
  open import Data.Fin.Properties using (any?)
  open import Relation.Nullary.Decidable using (_⊎?_)
  table : ∀ x → x ≡ k0 ⊎ ∃ λ y → x *₁₆ y ≡ k1
  table = toWitness {a? = all? λ x → (x ≟ k0) ⊎? any? (λ y → (x *₁₆ y) ≟ k1)} _
  go : x ≡ k0 ⊎ ∃ (λ y → x *₁₆ y ≡ k1) → ∃ λ y → x *₁₆ y ≡ k1
  go (inj₁ e) = ⊥-elim (ne e)
  go (inj₂ p) = p
