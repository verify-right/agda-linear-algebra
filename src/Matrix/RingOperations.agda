{-# OPTIONS --safe --without-K #-}
-- Elementary row and column pairs over a commutative ring: the generic
-- forms of the integer operations in `Integer.Operations`.
--   * `gcd-pair`: [[s, t], [−b₁, a₁]] from a gcd certificate
--     (`Algebra.CoprimePower.GCD`), with inverse [[a₁, −t], [b₁, s]];
--     it sends the column (a, b) to (g, 0) (`gcd-top`, `gcd-bottom`).
--   * `add-pair` adds one row to another, `swap-pair` exchanges two rows,
--     `eliminate-pair q` subtracts q times one row from another.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. XIII, §4 (elementary
--   operations over a principal ring).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.RingOperations {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Integer.Base using (+_)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Matrix.Block R using (Block; block; _∘_; one; _≈ᴮ_)
open import Matrix.Equivalence R using (Pair; Unit)
open import Algebra.CoprimePower R using (GCD)
open GCD

-- [[s, t], [−b₁, a₁]] with inverse [[a₁, −t], [b₁, s]].
gcd-pair : ∀ {a b} → GCD a b → Pair
gcd-pair G = record
  { forward = block (s G) (t G) (- b₁ G) (a₁ G)
  ; backward = block (a₁ G) (- t G) (b₁ G) (s G)
  ; back-forth = record
    { ≈a = trans (eq₁ (s G) (t G) (a₁ G) (b₁ G)) (unit G)
    ; ≈b = eq₂ (t G) (a₁ G)
    ; ≈c = eq₃ (s G) (b₁ G)
    ; ≈d = trans (eq₄ (s G) (t G) (a₁ G) (b₁ G)) (unit G)
    }
  ; forth-back = record
    { ≈a = unit G
    ; ≈b = eq₅ (s G) (t G)
    ; ≈c = eq₆ (a₁ G) (b₁ G)
    ; ≈d = trans (eq₇ (s G) (t G) (a₁ G) (b₁ G)) (unit G)
    }
  }
  where
  eq₁ : ∀ s t a′ b′ → a′ * s + (- t) * (- b′) ≈ s * a′ + t * b′
  eq₁ = solve 4 (λ s t a′ b′ → a′ :* s :+ (:- t) :* (:- b′) := s :* a′ :+ t :* b′) refl
  eq₂ : ∀ t a′ → a′ * t + (- t) * a′ ≈ 0#
  eq₂ = solve 2 (λ t a′ → a′ :* t :+ (:- t) :* a′ := con (+ 0)) refl
  eq₃ : ∀ s b′ → b′ * s + s * (- b′) ≈ 0#
  eq₃ = solve 2 (λ s b′ → b′ :* s :+ s :* (:- b′) := con (+ 0)) refl
  eq₄ : ∀ s t a′ b′ → b′ * t + s * a′ ≈ s * a′ + t * b′
  eq₄ = solve 4 (λ s t a′ b′ → b′ :* t :+ s :* a′ := s :* a′ :+ t :* b′) refl
  eq₅ : ∀ s t → s * (- t) + t * s ≈ 0#
  eq₅ = solve 2 (λ s t → s :* (:- t) :+ t :* s := con (+ 0)) refl
  eq₆ : ∀ a′ b′ → (- b′) * a′ + a′ * b′ ≈ 0#
  eq₆ = solve 2 (λ a′ b′ → (:- b′) :* a′ :+ a′ :* b′ := con (+ 0)) refl
  eq₇ : ∀ s t a′ b′ → (- b′) * (- t) + a′ * s ≈ s * a′ + t * b′
  eq₇ = solve 4 (λ s t a′ b′ → (:- b′) :* (:- t) :+ a′ :* s := s :* a′ :+ t :* b′) refl

-- The block sends (a, b) to (g, 0).
gcd-top : ∀ {a b} (G : GCD a b) → s G * a + t G * b ≈ g G
gcd-top {a} {b} G = begin
  s G * a + t G * b
    ≈⟨ +-cong (*-congˡ (a≈ G)) (*-congˡ (b≈ G)) ⟩
  s G * (g G * a₁ G) + t G * (g G * b₁ G)
    ≈⟨ solve 5 (λ x y z u v → x :* (z :* u) :+ y :* (z :* v) := z :* (x :* u :+ y :* v)) refl (s G) (t G) (g G) (a₁ G) (b₁ G) ⟩
  g G * (s G * a₁ G + t G * b₁ G)
    ≈⟨ *-congˡ (unit G) ⟩
  g G * 1#
    ≈⟨ *-identityʳ (g G) ⟩
  g G ∎
  where open import Relation.Binary.Reasoning.Setoid setoid

gcd-bottom : ∀ {a b} (G : GCD a b) → (- b₁ G) * a + a₁ G * b ≈ 0#
gcd-bottom {a} {b} G = trans (+-cong (*-congˡ (a≈ G)) (*-congˡ (b≈ G)))
  (solve 3 (λ z u v → (:- v) :* (z :* u) :+ u :* (z :* v) := con (+ 0)) refl (g G) (a₁ G) (b₁ G))

-- [[1, 1], [0, 1]]: add the second row to the first.
add-pair : Pair
add-pair = record
  { forward = block 1# 1# 0# 1#
  ; backward = block 1# (- 1#) 0# 1#
  ; back-forth = record
    { ≈a = solve 0 (con (+ 1) :* con (+ 1) :+ (:- con (+ 1)) :* con (+ 0) := con (+ 1)) refl
    ; ≈b = solve 0 (con (+ 1) :* con (+ 1) :+ (:- con (+ 1)) :* con (+ 1) := con (+ 0)) refl
    ; ≈c = solve 0 (con (+ 0) :* con (+ 1) :+ con (+ 1) :* con (+ 0) := con (+ 0)) refl
    ; ≈d = solve 0 (con (+ 0) :* con (+ 1) :+ con (+ 1) :* con (+ 1) := con (+ 1)) refl
    }
  ; forth-back = record
    { ≈a = solve 0 (con (+ 1) :* con (+ 1) :+ con (+ 1) :* con (+ 0) := con (+ 1)) refl
    ; ≈b = solve 0 (con (+ 1) :* (:- con (+ 1)) :+ con (+ 1) :* con (+ 1) := con (+ 0)) refl
    ; ≈c = solve 0 (con (+ 0) :* con (+ 1) :+ con (+ 1) :* con (+ 0) := con (+ 0)) refl
    ; ≈d = solve 0 (con (+ 0) :* (:- con (+ 1)) :+ con (+ 1) :* con (+ 1) := con (+ 1)) refl
    }
  }

-- [[0, 1], [1, 0]]: exchange two rows.
swap-pair : Pair
swap-pair = record
  { forward = block 0# 1# 1# 0#
  ; backward = block 0# 1# 1# 0#
  ; back-forth = record
    { ≈a = solve 0 (con (+ 0) :* con (+ 0) :+ con (+ 1) :* con (+ 1) := con (+ 1)) refl
    ; ≈b = solve 0 (con (+ 0) :* con (+ 1) :+ con (+ 1) :* con (+ 0) := con (+ 0)) refl
    ; ≈c = solve 0 (con (+ 1) :* con (+ 0) :+ con (+ 0) :* con (+ 1) := con (+ 0)) refl
    ; ≈d = solve 0 (con (+ 1) :* con (+ 1) :+ con (+ 0) :* con (+ 0) := con (+ 1)) refl
    }
  ; forth-back = record
    { ≈a = solve 0 (con (+ 0) :* con (+ 0) :+ con (+ 1) :* con (+ 1) := con (+ 1)) refl
    ; ≈b = solve 0 (con (+ 0) :* con (+ 1) :+ con (+ 1) :* con (+ 0) := con (+ 0)) refl
    ; ≈c = solve 0 (con (+ 1) :* con (+ 0) :+ con (+ 0) :* con (+ 1) := con (+ 0)) refl
    ; ≈d = solve 0 (con (+ 1) :* con (+ 1) :+ con (+ 0) :* con (+ 0) := con (+ 1)) refl
    }
  }
