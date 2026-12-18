{-# OPTIONS --safe --without-K #-}
-- The ring G = ℤ[φ], φ² = φ + 1, as pairs u + vφ of integers.
--
-- (u + vφ)(x + yφ) = (ux + vy) + (uy + vx + vy)φ   (A = B = 1 in
-- `Algebra.QuadraticAlgebra`), conjugate z̄ = (u + v) − vφ, norm
-- N z = u² + uv − v². `norm-mul`, `conj-mul` and z·z̄ = N z are ring
-- identities in ℤ. The ring structure is a `CommutativeRing` with
-- propositional equality, so `Algebra.CoprimePower` applies to it.
module Algebra.GoldenInteger where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; -_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; cong₂; sym; trans)

G : Set
G = ℤ × ℤ

infixl 6 _⊕_
infixl 7 _⊗_
_⊕_ : G → G → G
(u , v) ⊕ (x , y) = u + x , v + y

_⊗_ : G → G → G
(u , v) ⊗ (x , y) = u * x + v * y , u * y + v * x + v * y

⊖_ : G → G
⊖ (u , v) = - u , - v

𝟘 𝟙 φ : G
𝟘 = + 0 , + 0
𝟙 = + 1 , + 0
φ = + 0 , + 1

pair : ∀ {a b c d : ℤ} → a ≡ c → b ≡ d → (a , b) ≡ (c , d)
pair = cong₂ _,_

private
  add-assoc : ∀ a c e → (a + c) + e ≡ a + (c + e)
  add-assoc = solve-∀
  add-comm : ∀ a c → a + c ≡ c + a
  add-comm = solve-∀
  add-id : ∀ a → + 0 + a ≡ a
  add-id = solve-∀
  add-id′ : ∀ a → a + + 0 ≡ a
  add-id′ = solve-∀
  add-inv : ∀ a → - a + a ≡ + 0
  add-inv = solve-∀
  add-inv′ : ∀ a → a + - a ≡ + 0
  add-inv′ = solve-∀
  mul-assoc₀ : ∀ a b c d e f → (a * c + b * d) * e + (a * d + b * c + b * d) * f ≡ a * (c * e + d * f) + b * (c * f + d * e + d * f)
  mul-assoc₀ = solve-∀
  mul-assoc₁ : ∀ a b c d e f → (a * c + b * d) * f + (a * d + b * c + b * d) * e + (a * d + b * c + b * d) * f
                ≡ a * (c * f + d * e + d * f) + b * (c * e + d * f) + b * (c * f + d * e + d * f)
  mul-assoc₁ = solve-∀
  id₀ˡ : ∀ a b → + 1 * a + + 0 * b ≡ a
  id₀ˡ = solve-∀
  id₁ˡ : ∀ a b → + 1 * b + + 0 * a + + 0 * b ≡ b
  id₁ˡ = solve-∀
  id₀ʳ : ∀ a b → a * + 1 + b * + 0 ≡ a
  id₀ʳ = solve-∀
  id₁ʳ : ∀ a b → a * + 0 + b * + 1 + b * + 0 ≡ b
  id₁ʳ = solve-∀
  comm₀ : ∀ a b c d → a * c + b * d ≡ c * a + d * b
  comm₀ = solve-∀
  comm₁ : ∀ a b c d → a * d + b * c + b * d ≡ c * b + d * a + d * b
  comm₁ = solve-∀
  distrib₀ : ∀ a b c d e f → a * (c + e) + b * (d + f) ≡ (a * c + b * d) + (a * e + b * f)
  distrib₀ = solve-∀
  distrib₁ : ∀ a b c d e f → a * (d + f) + b * (c + e) + b * (d + f) ≡ (a * d + b * c + b * d) + (a * f + b * e + b * f)
  distrib₁ = solve-∀

private
  distrib₀ʳ : ∀ a b c d e f → (c + e) * a + (d + f) * b ≡ (c * a + d * b) + (e * a + f * b)
  distrib₀ʳ = solve-∀
  distrib₁ʳ : ∀ a b c d e f → (c + e) * b + (d + f) * a + (d + f) * b ≡ (c * b + d * a + d * b) + (e * b + f * a + f * b)
  distrib₁ʳ = solve-∀

isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙
isRing = record
  { isRing = record
    { +-isAbelianGroup = record
      { isGroup = record
        { isMonoid = record
          { isSemigroup = record
            { isMagma = record { isEquivalence = P.isEquivalence ; ∙-cong = cong₂ _⊕_ }
            ; assoc = λ { (a , b) (c , d) (e , f) → pair (add-assoc a c e) (add-assoc b d f) } }
          ; identity = (λ { (a , b) → pair (add-id a) (add-id b) }) , (λ { (a , b) → pair (add-id′ a) (add-id′ b) }) }
        ; inverse = (λ { (a , b) → pair (add-inv a) (add-inv b) }) , (λ { (a , b) → pair (add-inv′ a) (add-inv′ b) })
        ; ⁻¹-cong = cong ⊖_ }
      ; comm = λ { (a , b) (c , d) → pair (add-comm a c) (add-comm b d) } }
    ; *-cong = cong₂ _⊗_
    ; *-assoc = λ { (a , b) (c , d) (e , f) → pair (mul-assoc₀ a b c d e f) (mul-assoc₁ a b c d e f) }
    ; *-identity = (λ { (a , b) → pair (id₀ˡ a b) (id₁ˡ a b) }) , (λ { (a , b) → pair (id₀ʳ a b) (id₁ʳ a b) })
    ; distrib = (λ { (a , b) (c , d) (e , f) → pair (distrib₀ a b c d e f) (distrib₁ a b c d e f) })
              , (λ { (a , b) (c , d) (e , f) → pair (distrib₀ʳ a b c d e f) (distrib₁ʳ a b c d e f) }) }
  ; *-comm = λ { (a , b) (c , d) → pair (comm₀ a b c d) (comm₁ a b c d) } }

ring : CommutativeRing _ _
ring = record { isCommutativeRing = isRing }
