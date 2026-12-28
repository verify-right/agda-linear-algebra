{-# OPTIONS --safe --without-K #-}
-- ℤ[√d] as a commutative ring, and ideals of it.
--
-- Z[√ d] with x + y√d and (x + y√d)(u + v√d) = (xu + d·yv) + (xv + yu)√d is a commutative ring
-- (`Z[√]-ring`, propositional equality). Every law is two integer polynomial identities, proved by the ring solver.
-- Consequently `Algebra.MinorIdealPower.IsIdeal` applies to its ideals (`Algebra.MinorIdealPower`).
-- `prime-ideal p r` is the ideal (p, √d − r) = { x + y√d : p ∣ x + y·r }, the prime of norm p above p when r² ≡ d (mod p).
-- Reference: Neukirch, Algebraic Number Theory, Ch. I §8 (Prop. 8.3, decomposition of p in quadratic fields).
module Arithmetic.QuadraticIntegerRing where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Structures using (IsCommutativeRing; IsRing; IsAbelianGroup; IsGroup; IsMonoid; IsSemigroup; IsMagma)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_; -_)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; _+√_; re; im; _⊗_)

module _ (d : ℤ) where
  infixl 6 _⊕_
  _⊕_ : Z[√ d ] → Z[√ d ] → Z[√ d ]
  (x +√ y) ⊕ (u +√ v) = (x + u) +√ (y + v)

  ⊖_ : Z[√ d ] → Z[√ d ]
  ⊖ (x +√ y) = (- x) +√ (- y)

  𝟎 𝟏 : Z[√ d ]
  𝟎 = (+ 0) +√ (+ 0)
  𝟏 = (+ 1) +√ (+ 0)

  private
    ext : ∀ {x y u v : ℤ} → x ≡ u → y ≡ v → _≡_ {A = Z[√ d ]} (x +√ y) (u +√ v)
    ext = P.cong₂ (_+√_ {d})

    ⊕-assoc : ∀ a b c → (a ⊕ b) ⊕ c ≡ a ⊕ (b ⊕ c)
    ⊕-assoc (x +√ y) (u +√ v) (s +√ t) = ext (go x u s) (go y v t)
      where go : ∀ (a b c : ℤ) → (a + b) + c ≡ a + (b + c)
            go = solve-∀

    ⊕-comm : ∀ a b → a ⊕ b ≡ b ⊕ a
    ⊕-comm (x +√ y) (u +√ v) = ext (go x u) (go y v)
      where go : ∀ (a b : ℤ) → a + b ≡ b + a
            go = solve-∀

    ⊕-idˡ : ∀ a → 𝟎 ⊕ a ≡ a
    ⊕-idˡ (x +√ y) = ext (go x) (go y)
      where go : ∀ (a : ℤ) → + 0 + a ≡ a
            go = solve-∀

    ⊕-invˡ : ∀ a → (⊖ a) ⊕ a ≡ 𝟎
    ⊕-invˡ (x +√ y) = ext (go x) (go y)
      where go : ∀ (a : ℤ) → - a + a ≡ + 0
            go = solve-∀

    ⊗-assoc : ∀ a b c → (a ⊗ b) ⊗ c ≡ a ⊗ (b ⊗ c)
    ⊗-assoc (x +√ y) (u +√ v) (s +√ t) = ext (go₁ d x y u v s t) (go₂ d x y u v s t)
      where
      go₁ : ∀ d x y u v s t → (x * u + d * (y * v)) * s + d * ((x * v + y * u) * t) ≡ x * (u * s + d * (v * t)) + d * (y * (u * t + v * s))
      go₁ = solve-∀
      go₂ : ∀ d x y u v s t → (x * u + d * (y * v)) * t + (x * v + y * u) * s ≡ x * (u * t + v * s) + y * (u * s + d * (v * t))
      go₂ = solve-∀

    ⊗-comm : ∀ a b → a ⊗ b ≡ b ⊗ a
    ⊗-comm (x +√ y) (u +√ v) = ext (go₁ d x y u v) (go₂ x y u v)
      where
      go₁ : ∀ d x y u v → x * u + d * (y * v) ≡ u * x + d * (v * y)
      go₁ = solve-∀
      go₂ : ∀ x y u v → x * v + y * u ≡ u * y + v * x
      go₂ = solve-∀

    ⊗-idˡ : ∀ a → 𝟏 ⊗ a ≡ a
    ⊗-idˡ (x +√ y) = ext (go₁ d x y) (go₂ x y)
      where
      go₁ : ∀ d x y → + 1 * x + d * (+ 0 * y) ≡ x
      go₁ = solve-∀
      go₂ : ∀ x y → + 1 * y + + 0 * x ≡ y
      go₂ = solve-∀

    distribˡ : ∀ a b c → a ⊗ (b ⊕ c) ≡ (a ⊗ b) ⊕ (a ⊗ c)
    distribˡ (x +√ y) (u +√ v) (s +√ t) = ext (go₁ d x y u v s t) (go₂ x y u v s t)
      where
      go₁ : ∀ d x y u v s t → x * (u + s) + d * (y * (v + t)) ≡ (x * u + d * (y * v)) + (x * s + d * (y * t))
      go₁ = solve-∀
      go₂ : ∀ x y u v s t → x * (v + t) + y * (u + s) ≡ (x * v + y * u) + (x * t + y * s)
      go₂ = solve-∀

  Z[√]-ring : CommutativeRing _ _
  Z[√]-ring = record
    { Carrier = Z[√ d ] ; _≈_ = _≡_ ; _+_ = _⊕_ ; _*_ = _⊗_ ; -_ = ⊖_ ; 0# = 𝟎 ; 1# = 𝟏
    ; isCommutativeRing = record
      { isRing = record
        { +-isAbelianGroup = record
          { isGroup = record
            { isMonoid = record
              { isSemigroup = record { isMagma = record { isEquivalence = P.isEquivalence ; ∙-cong = P.cong₂ _⊕_ } ; assoc = ⊕-assoc }
              ; identity = ⊕-idˡ , (λ a → P.trans (⊕-comm a 𝟎) (⊕-idˡ a)) }
            ; inverse = ⊕-invˡ , (λ a → P.trans (⊕-comm a (⊖ a)) (⊕-invˡ a))
            ; ⁻¹-cong = P.cong ⊖_ }
          ; comm = ⊕-comm }
        ; *-cong = P.cong₂ _⊗_
        ; *-assoc = ⊗-assoc
        ; *-identity = ⊗-idˡ , (λ a → P.trans (⊗-comm a 𝟏) (⊗-idˡ a))
        ; distrib = distribˡ , (λ c a b → P.trans (⊗-comm (a ⊕ b) c) (P.trans (distribˡ c a b) (P.cong₂ _⊕_ (⊗-comm c a) (⊗-comm c b)))) }
      ; *-comm = ⊗-comm } }

------------------------------------------------------------------------
-- The ideal (p, √d − r)

import Algebra.MinorIdealPower as IP

-- Membership: p ∣ x + y·r.
InPrime : ∀ (d p r : ℤ) → Z[√ d ] → Set
InPrime d p r (x +√ y) = Σ ℤ (λ k → x + y * r ≡ k * p)

-- If r² = d + k₀p, then { x + y√d : p ∣ x + y r } is an ideal of ℤ[√d].
prime-ideal : ∀ d p r k₀ → r * r ≡ d + k₀ * p → IP.IsIdeal (Z[√]-ring d) (InPrime d p r)
prime-ideal d p r k₀ rr = record
  { resp = λ { refl h → h }
  ; zero∈ = + 0 , solve-∀′
  ; add = λ { {x +√ y} {u +√ v} (k , e) (l , f) → k + l , sum x y u v k l e f }
  ; scale = λ { (u +√ v) {x +√ y} (k , e) → (u * k + v * (r * k) - v * (y * k₀)) , mul u v x y k e } }
  where
  solve-∀′ : (+ 0) + (+ 0) * r ≡ + 0 * p
  solve-∀′ = refl
  sum : ∀ x y u v k l → x + y * r ≡ k * p → u + v * r ≡ l * p → (x + u) + (y + v) * r ≡ (k + l) * p
  sum x y u v k l e f = P.trans (go r x y u v) (P.trans (P.cong₂ _+_ e f) (P.sym (dist p k l)))
    where go : ∀ (r x y u v : ℤ) → (x + u) + (y + v) * r ≡ (x + y * r) + (u + v * r)
          go = solve-∀
          dist : ∀ (p k l : ℤ) → (k + l) * p ≡ k * p + l * p
          dist = solve-∀
  key : ∀ (u v y r p k k₀ : ℤ) →
    (u * (k * p - y * r) + (r * r - k₀ * p) * (v * y)) + (u * y + v * (k * p - y * r)) * r ≡ (u * k + v * (r * k) - v * (y * k₀)) * p
  key = solve-∀
  x-eq : ∀ x y k → x + y * r ≡ k * p → x ≡ k * p - y * r
  x-eq x y k e = P.trans (lem x (y * r)) (P.cong (_- y * r) e)
    where lem : ∀ (a b : ℤ) → a ≡ (a + b) - b
          lem = solve-∀
  d-eq : d ≡ r * r - k₀ * p
  d-eq = P.trans (lem d (k₀ * p)) (P.cong (_- k₀ * p) (P.sym rr))
    where lem : ∀ (a b : ℤ) → a ≡ (a + b) - b
          lem = solve-∀
  mul : ∀ u v x y k → x + y * r ≡ k * p → (u * x + d * (v * y)) + (u * y + v * x) * r ≡ (u * k + v * (r * k) - v * (y * k₀)) * p
  mul u v x y k e = P.trans
    (P.cong₂ (λ x′ d′ → (u * x′ + d′ * (v * y)) + (u * y + v * x′) * r) (x-eq x y k e) d-eq)
    (key u v y r p k k₀)
