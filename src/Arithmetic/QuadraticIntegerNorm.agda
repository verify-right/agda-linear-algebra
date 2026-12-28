{-# OPTIONS --safe --without-K #-}
-- The norm valuation on ℤ[√d] and its product formula, in integer form.
--
-- Let d ∈ ℤ and ℤ[√d] = { x + y√d : x, y ∈ ℤ }. The norm is N(x + y√d) = x² − d·y².
-- For a prime p set w_p(a) = v_p(|N a|), the p-adic valuation of the norm (`NumberTheory.Valuation`).
-- This is the sum over primes 𝔭 above p of f(𝔭)·v_𝔭(a), where f is the residue degree, so it is the
-- local factor of the norm in the product formula for the number field ℚ(√d).
--
--   `norm-mul`:        N(ab) = N(a)·N(b); `regular-mul`: nonzero norms are closed under products.
--   `w-mul`:           w_p(ab) = w_p(a) + w_p(b) for a prime p and nonzero norms.
--   `norm-product`:    if a list S of distinct primes covers |N a| then ∏_{p∈S} p^{w_p(a)} = |N a|
--                      (`Arithmetic.RationalProductFormula.budget-valuation`).
--   `norm-nonzero`:    if d is not a square (`NonSquare`), every a ≠ 0 has N(a) ≠ 0, so |N a| ≥ 1.
--   `content-divides-norm`: if m divides both coordinates of a, then m² divides N(a).
-- Source: Bombieri–Gubler, Heights in Diophantine Geometry, §1.3–1.4 (norm form of the product formula over a
-- number field).
-- The valuations at the prime ideals themselves are not defined here.
module Arithmetic.QuadraticIntegerNorm where

open import Data.Nat.Base as ℕ using (ℕ; _^_; NonZero)
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _-_; _*_) renaming (∣_∣ to ∣_∣ᶻ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_×_; _,_; Σ)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Nat.Primality using (Prime)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Arithmetic.PrimeBudget using (base; Primes; budget)
open import Arithmetic.RationalProductFormula using (val; budget-valuation; Covers)
import Data.Nat.Properties as NP
import NumberTheory.Valuation as V

-- x + y√d.
record Z[√_] (d : ℤ) : Set where
  constructor _+√_
  field
    re im : ℤ
open Z[√_]

module _ {d : ℤ} where

  _⊗_ : Z[√ d ] → Z[√ d ] → Z[√ d ]
  (x +√ y) ⊗ (u +√ v) = (x * u + d * (y * v)) +√ (x * v + y * u)

  norm : Z[√ d ] → ℤ
  norm (x +√ y) = x * x - d * (y * y)

norm-mul : ∀ d (a b : Z[√ d ]) → norm (a ⊗ b) ≡ norm a * norm b
norm-mul d (x +√ y) (u +√ v) = go d x y u v
  where
  go : ∀ d x y u v → (x * u + d * (y * v)) * (x * u + d * (y * v)) - d * ((x * v + y * u) * (x * v + y * u))
    ≡ (x * x - d * (y * y)) * (u * u - d * (v * v))
  go = solve-∀

-- Elements of nonzero norm.
Regular : ∀ {d} → Z[√ d ] → Set
Regular a = ∣ norm a ∣ᶻ ≢ 0

private
  nz : ∀ {d} (a : Z[√ d ]) → Regular a → NonZero ∣ norm a ∣ᶻ
  nz a r = ℕ.>-nonZero (NP.n≢0⇒n>0 r)

-- The valuation of the norm at the prime base q.
w : ∀ {d} q (a : Z[√ d ]) → Regular a → ℕ
w q a r = val q ∣ norm a ∣ᶻ {{nz a r}}

regular-mul : ∀ {d} (a b : Z[√ d ]) → Regular a → Regular b → Regular (a ⊗ b)
regular-mul {d} a b ra rb e with NP.m*n≡0⇒m≡0∨n≡0 ∣ norm a ∣ᶻ
  (P.trans (P.sym (ZP.∣i*j∣≡∣i∣*∣j∣ (norm a) (norm b))) (P.trans (P.cong ∣_∣ᶻ (P.sym (norm-mul d a b))) e))
... | inj₁ z = ra z
... | inj₂ z = rb z

private
  val-cong : ∀ q {m n} .{{_ : NonZero m}} .{{_ : NonZero n}} → m ≡ n → val q m ≡ val q n
  val-cong q refl = refl

-- w_p(ab) = w_p(a) + w_p(b), for a prime p = base q.
w-mul : ∀ {d} q → Prime (base q) → (a b : Z[√ d ]) (ra : Regular a) (rb : Regular b) →
  w q (a ⊗ b) (regular-mul a b ra rb) ≡ w q a ra ℕ.+ w q b rb
w-mul {d} q pp a b ra rb = P.trans
  (val-cong q {{nz (a ⊗ b) (regular-mul a b ra rb)}} {{NP.m*n≢0 ∣ norm a ∣ᶻ ∣ norm b ∣ᶻ {{nz a ra}} {{nz b rb}}}}
    (P.trans (P.cong ∣_∣ᶻ (norm-mul d a b)) (ZP.∣i*j∣≡∣i∣*∣j∣ (norm a) (norm b))))
  (V.valuation-mul q pp ∣ norm a ∣ᶻ ∣ norm b ∣ᶻ {{nz a ra}} {{nz b rb}})

-- |N a| = ∏_{p∈S} p^{w_p(a)} when S covers |N a|.
norm-product : ∀ {d} (a : Z[√ d ]) (r : Regular a) qs → Primes qs → Unique qs → Covers qs ∣ norm a ∣ᶻ →
  budget (λ q → w q a r) qs ≡ ∣ norm a ∣ᶻ
norm-product a r qs ps us cov = budget-valuation ∣ norm a ∣ᶻ qs {{nz a r}} ps us cov

-- If the coordinates of a are divisible by m, then m² divides N(a).
content-divides-norm : ∀ {d} m (a : Z[√ d ]) → Σ ℤ (λ p → re a ≡ p * m) → Σ ℤ (λ q → im a ≡ q * m) →
  Σ ℤ (λ r → norm a ≡ r * (m * m))
content-divides-norm {d} m (x +√ y) (p , ex) (q , ey) = (p * p - d * (q * q)) , P.trans
  (P.cong₂ (λ x′ y′ → x′ * x′ - d * (y′ * y′)) ex ey) (go d m p q)
  where
  go : ∀ d m p q → (p * m) * (p * m) - d * ((q * m) * (q * m)) ≡ (p * p - d * (q * q)) * (m * m)
  go = solve-∀

-- A non-square d gives only the zero element norm zero.
NonSquare : ℤ → Set
NonSquare d = ∀ x y → x * x ≡ d * (y * y) → x ≡ + 0 × y ≡ + 0

norm-nonzero : ∀ {d} → NonSquare d → ∀ (a : Z[√ d ]) → a ≢ ((+ 0) +√ (+ 0)) → Regular a
norm-nonzero {d} ns (x +√ y) ne z with ns x y (ZP.i-j≡0⇒i≡j (x * x) (d * (y * y)) (ZP.∣i∣≡0⇒i≡0 z))
... | refl , refl = ne refl
