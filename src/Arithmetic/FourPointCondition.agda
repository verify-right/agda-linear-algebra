{-# OPTIONS --safe --without-K #-}
-- The four-point condition for wire exponents, and the cut metrics that satisfy it.
--
-- On four points 0,1,2,3 a function d : Fin 4 → Fin 4 → ℕ satisfies the four-point condition (Buneman) if
--
--   d 0 2 + d 1 3 ≤ max (d 0 1 + d 2 3) (d 0 3 + d 1 2).                       (`FourPoint`)
--
-- A metric on at most four points embeds in a tree exactly when it satisfies this condition for every
-- labelling of the points (Buneman 1974; Semple–Steel, *Phylogenetics*, Thm 7.2.6). Only the labelling
-- with the pairs {0,2}, {1,3} opposite is used here, as in the statement of `hasNonTreeFunctional`.
-- A tensor with legs at the four points, equal to an identity matrix of size m on the legs p and q (a wire),
-- has the value m ^ d p q under a functional F; the condition is the same one multiplicatively
-- (`four-point-pow`).
--
-- Results:
--   cut-four-point   For a 2-colouring c of the four points, the cut metric d p q = 1 if c p ≠ c q and 0
--                    otherwise satisfies `FourPoint`. A flattening rank across a cut takes the value
--                    m ^ (cut c p q) on the wire at p and q, so it is a one-edge tree.
--   sum-not-four-point  The sum of the cut metrics of {0,1}|{2,3} and {1,2}|{0,3} violates `FourPoint`
--                    (4 > 2): a product of two flattening ranks across crossing cuts is not a tree.
--   four-point-pow   `FourPoint d` gives m^(d 0 2) · m^(d 1 3) ≤ max (m^(d 0 1) · m^(d 2 3)) (m^(d 0 3) · m^(d 1 2)).
--
-- Source: `New/Seed/Main.lean` (head comment): "On the m × m identity matrix with legs at p and q (a wire) F
-- has the value m ^ d p q for a pseudometric d. The theorem: for some F on four points
-- d 0 2 + d 1 3 > max (d 0 1 + d 2 3) (d 0 3 + d 1 2), which is impossible in a tree. The rank across a cut of
-- the points gives a tree with one edge." The existence of such F (`hasNonTreeFunctional`) is not proved here.
module Arithmetic.FourPointCondition where

open import Relation.Nullary.Decidable using (toWitness; toWitnessFalse)
open import Data.Nat.Properties using (_≤?_)
open import Data.Unit.Base using (tt)
open import Data.Nat.Base using (ℕ; suc; _+_; _*_; _^_; _⊔_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
open import Relation.Nullary using (¬_)

Metric : Set
Metric = Fin 4 → Fin 4 → ℕ

-- Points as in the source: 0 1 2 3, with 0,2 and 1,3 opposite.
p₀ p₁ p₂ p₃ : Fin 4
p₀ = zero
p₁ = suc zero
p₂ = suc (suc zero)
p₃ = suc (suc (suc zero))

FourPoint : Metric → Set
FourPoint d = d p₀ p₂ + d p₁ p₃ ≤ (d p₀ p₁ + d p₂ p₃) ⊔ (d p₀ p₃ + d p₁ p₂)

-- The cut metric of a 2-colouring.
sep : Bool → Bool → ℕ
sep true false = 1
sep false true = 1
sep _ _ = 0

cut : (Fin 4 → Bool) → Metric
cut c p q = sep (c p) (c q)

cut-four-point : ∀ c → FourPoint (cut c)
cut-four-point c = go (c p₀) (c p₁) (c p₂) (c p₃)
  where
  go : ∀ a b x y → sep a x + sep b y ≤ (sep a b + sep x y) ⊔ (sep a y + sep b x)
  go true true true true = toWitness {a? = _ ≤? _} tt
  go true true true false = toWitness {a? = _ ≤? _} tt
  go true true false true = toWitness {a? = _ ≤? _} tt
  go true true false false = toWitness {a? = _ ≤? _} tt
  go true false true true = toWitness {a? = _ ≤? _} tt
  go true false true false = toWitness {a? = _ ≤? _} tt
  go true false false true = toWitness {a? = _ ≤? _} tt
  go true false false false = toWitness {a? = _ ≤? _} tt
  go false true true true = toWitness {a? = _ ≤? _} tt
  go false true true false = toWitness {a? = _ ≤? _} tt
  go false true false true = toWitness {a? = _ ≤? _} tt
  go false true false false = toWitness {a? = _ ≤? _} tt
  go false false true true = toWitness {a? = _ ≤? _} tt
  go false false true false = toWitness {a? = _ ≤? _} tt
  go false false false true = toWitness {a? = _ ≤? _} tt
  go false false false false = toWitness {a? = _ ≤? _} tt

-- Colourings of the two crossing cuts {0,1}|{2,3} and {1,2}|{0,3}.
c₁ c₂ : Fin 4 → Bool
c₁ (zero) = true
c₁ (suc zero) = true
c₁ _ = false
c₂ (suc zero) = true
c₂ (suc (suc zero)) = true
c₂ _ = false

sum-not-four-point : ¬ FourPoint (λ p q → cut c₁ p q + cut c₂ p q)
sum-not-four-point = toWitnessFalse {a? = _ ≤? _} tt

-- Multiplicative form: wire values m ^ d p q.
pow-mono : ∀ m → 1 ≤ m → ∀ {a b} → a ≤ b → m ^ a ≤ m ^ b
pow-mono (suc m) _ = NP.^-monoʳ-≤ (suc m)

pow-⊔ : ∀ m a b → 1 ≤ m → m ^ (a ⊔ b) ≡ m ^ a ⊔ m ^ b
pow-⊔ m a b 1≤m with NP.≤-total a b
... | inj₁ a≤b = P.trans (P.cong (m ^_) (NP.m≤n⇒m⊔n≡n a≤b)) (P.sym (NP.m≤n⇒m⊔n≡n (pow-mono m 1≤m a≤b)))
... | inj₂ b≤a = P.trans (P.cong (m ^_) (NP.m≥n⇒m⊔n≡m b≤a)) (P.sym (NP.m≥n⇒m⊔n≡m (pow-mono m 1≤m b≤a)))

four-point-pow : ∀ m d → 1 ≤ m → FourPoint d →
  m ^ d p₀ p₂ * m ^ d p₁ p₃ ≤ (m ^ d p₀ p₁ * m ^ d p₂ p₃) ⊔ (m ^ d p₀ p₃ * m ^ d p₁ p₂)
four-point-pow m d 1≤m fp = P.subst₂ _≤_ (NP.^-distribˡ-+-* m (d p₀ p₂) (d p₁ p₃))
  (P.trans (pow-⊔ m (d p₀ p₁ + d p₂ p₃) (d p₀ p₃ + d p₁ p₂) 1≤m) (P.cong₂ _⊔_ (NP.^-distribˡ-+-* m (d p₀ p₁) (d p₂ p₃)) (NP.^-distribˡ-+-* m (d p₀ p₃) (d p₁ p₂))))
  (pow-mono m 1≤m {d p₀ p₂ + d p₁ p₃} {(d p₀ p₁ + d p₂ p₃) ⊔ (d p₀ p₃ + d p₁ p₂)} fp)

-- With m = 2 the two crossing cuts multiply to a non-tree: 4 · 4 > max (2 · 2, 2 · 2).
product-not-tree : ¬ (2 ^ (cut c₁ p₀ p₂ + cut c₂ p₀ p₂) * 2 ^ (cut c₁ p₁ p₃ + cut c₂ p₁ p₃) ≤
  (2 ^ (cut c₁ p₀ p₁ + cut c₂ p₀ p₁) * 2 ^ (cut c₁ p₂ p₃ + cut c₂ p₂ p₃)) ⊔
  (2 ^ (cut c₁ p₀ p₃ + cut c₂ p₀ p₃) * 2 ^ (cut c₁ p₁ p₂ + cut c₂ p₁ p₂)))
product-not-tree = toWitnessFalse {a? = _ ≤? _} tt
