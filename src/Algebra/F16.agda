{-# OPTIONS --safe --without-K #-}
-- The field 𝔽₁₆ = 𝔽₂(α), α⁴ = α + 1, on Fin 16 by a₀ + a₁α + a₂α² + a₃α³ ↦ a₀ + 2a₁ + 4a₂ + 8a₃.
-- Addition is bitwise xor; multiplication is Horner's rule with multiplication by α
-- (shift, then reduce by α⁴ = α + 1).  The field laws are decided by exhaustive
-- evaluation (`law1`–`law3`, as in `Algebra.F4`).
module Algebra.F16 where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _∸_)
open import Data.Nat.DivMod using (_/_; _%_; _mod_)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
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
x +₁₆ y = xr 4 (toℕ x) (toℕ y) mod 16
x *₁₆ y = mulℕ (toℕ x) (toℕ y) mod 16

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
