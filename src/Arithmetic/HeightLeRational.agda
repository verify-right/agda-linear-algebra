{-# OPTIONS --safe --without-K #-}
-- A calculus of heights for families of rational numbers (integer form), with no fixed set of primes.
--
-- A rational is a/d with a ∈ ℤ, d ≥ 1. For a prime p = q + 2 (`Arithmetic.PrimeBudget.base`), the bound
-- ‖a/d‖_p ≤ p^h means v_p(d) ≤ h + v_p(a), stated without valuations as
--   `Local q h (a/d)`:   p^k ∣ d  implies  p^k ∣ p^h·∣a∣   for every k.
-- A family y gives a rational y q for each q. `HeightLe C y` says that for some multiplier H = a/d ≠ 0
--   * ∣a∣ ≤ A·d,
--   * ‖H·y_q‖_p ≤ p^{h_q} at every prime p = q + 2,
--   * A·∏_{q∈S} p^{h_q} ≤ C for every finite list S of distinct primes.
-- This is the multiplicative form (C = exp c) of the height of grh-lean `New.HeightLe`, with the p-adic
-- embeddings of an algebraic number replaced by the p-adic valuations of ℚ.
--
-- Laws: `one`, `mul`, `pow`, `prod`, `mono`; `nonneg-of-one` : HeightLe C 1 → 1 ≤ C. For the last, a list S
-- covering the denominator d (`covering-list`) gives d = ∏_S p^{v_p d} (`budget-valuation`), which divides
-- ∏_S p^{h_p}·∣a∣, hence ∣a∣ ≤ A·d ≤ A·∏_S p^{h_p}·∣a∣ ≤ C·∣a∣.
-- `Arithmetic.HeightLe` is the variant with denominators supported on a fixed prime list.
-- Source: grh-lean `New.HeightLe.{mono,mul,prod,pow,nonneg_of_one}`; Bombieri–Gubler, Heights in Diophantine
-- Geometry, ch. 1.
module Arithmetic.HeightLeRational where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; ∣-trans; ∣⇒≤; 1∣_; n∣m*n; *-monoʳ-∣; *-monoˡ-∣)
open import Data.Nat.Primality using (Prime)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Integer.Base as ℤ using (ℤ; +_) renaming (∣_∣ to ∣_∣ᶻ; _*_ to _*ᶻ_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (List; []; _∷_; map; foldr)
open import Data.List.Relation.Unary.All as All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Arithmetic.PrimeBudget using (base; Primes; budget; combine-listed)
open import Arithmetic.BudgetLaws using (budget-+; budget-zero; budget-pos)
open import Arithmetic.PrimePowerSplit using (prime-power-split)
open import Arithmetic.RationalProductFormula using (val; budget-valuation; covering-list)
import NumberTheory.Valuation as V
open +-*-Solver
open import Function.Bundles using (module Equivalence)

------------------------------------------------------------------------
-- Rationals and local bounds

record Q : Set where
  constructor _/_
  field
    num : ℤ
    den : ℕ
    {{den-nz}} : NonZero den
open Q

infixl 7 _*ᵠ_
_*ᵠ_ : Q → Q → Q
(a / d) *ᵠ (b / d′) = _/_ (a *ᶻ b) (d * d′) {{NP.m*n≢0 d d′}}

oneᵠ : Q
oneᵠ = (+ 1) / 1

_^ᵠ_ : Q → ℕ → Q
z ^ᵠ zero = oneᵠ
z ^ᵠ suc n = z *ᵠ (z ^ᵠ n)

Local : ℕ → ℕ → Q → Set
Local q h z = ∀ k → base q ^ k ∣ den z → base q ^ k ∣ base q ^ h * ∣ num z ∣ᶻ

Arch : ℕ → Q → Set
Arch A z = ∣ num z ∣ᶻ ≤ A * den z

private
  swap : ∀ a b c d → (a * b) * (c * d) ≡ (a * c) * (b * d)
  swap = solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl

  *-mono-∣ : ∀ {m n o p} → m ∣ n → o ∣ p → m * o ∣ n * p
  *-mono-∣ {n = n} {o} x y = ∣-trans (*-monoˡ-∣ o x) (*-monoʳ-∣ n y)

private
  rhs-eq : ∀ (p : ℕ) h h′ (a b : ℤ) → p ^ (h + h′) * ∣ a *ᶻ b ∣ᶻ ≡ (p ^ h * ∣ a ∣ᶻ) * (p ^ h′ * ∣ b ∣ᶻ)
  rhs-eq p h h′ a b = P.trans (P.cong₂ _*_ (NP.^-distribˡ-+-* p h h′) (ZP.∣i*j∣≡∣i∣*∣j∣ a b))
    (swap (p ^ h) (p ^ h′) ∣ a ∣ᶻ ∣ b ∣ᶻ)

  core : ∀ (p : ℕ) h h′ (a b : ℤ) k₁ k₂ → p ^ k₁ ∣ p ^ h * ∣ a ∣ᶻ → p ^ k₂ ∣ p ^ h′ * ∣ b ∣ᶻ →
    p ^ (k₁ + k₂) ∣ p ^ (h + h′) * ∣ a *ᶻ b ∣ᶻ
  core p h h′ a b k₁ k₂ x y =
    P.subst₂ _∣_ (P.sym (NP.^-distribˡ-+-* p k₁ k₂)) (P.sym (rhs-eq p h h′ a b)) (*-mono-∣ x y)

local-mul : ∀ q → Prime (base q) → ∀ {h h′} z w → Local q h z → Local q h′ w → Local q (h + h′) (z *ᵠ w)
local-mul q pp {h} {h′} (a / d) (b / d′) x y k div =
  go (prime-power-split q pp d d′ k div)
  where
  go : (Σ ℕ λ k₁ → Σ ℕ λ k₂ → (k₁ + k₂ ≡ k) × (base q ^ k₁ ∣ d) × (base q ^ k₂ ∣ d′)) →
       base q ^ k ∣ base q ^ (h + h′) * ∣ a *ᶻ b ∣ᶻ
  go (k₁ , k₂ , eq , d₁ , d₂) = P.subst (λ k → base q ^ k ∣ base q ^ (h + h′) * ∣ a *ᶻ b ∣ᶻ) eq
    (core (base q) h h′ a b k₁ k₂ (x k₁ d₁) (y k₂ d₂))

arch-mul : ∀ {A A′} z w → Arch A z → Arch A′ w → Arch (A * A′) (z *ᵠ w)
arch-mul {A} {A′} (a / d) (b / d′) x y =
  NP.≤-trans (NP.≤-reflexive (ZP.∣i*j∣≡∣i∣*∣j∣ a b)) (NP.≤-trans (NP.*-mono-≤ x y)
    (NP.≤-reflexive (solve 4 (λ A d A′ d′ → (A :* d) :* (A′ :* d′) := (A :* A′) :* (d :* d′)) refl A d A′ d′)))

------------------------------------------------------------------------
-- Heights

Family : Set
Family = ℕ → Q

_*ᵠᵐ_ : Family → Family → Family
(y *ᵠᵐ y′) q = y q *ᵠ y′ q

oneᵠᵐ : Family
oneᵠᵐ _ = oneᵠ

record HeightLe (C : ℕ) (y : Family) : Set where
  field
    H : Q
    nonzero : num H ≢ + 0
    A : ℕ
    arch : Arch A H
    h : ℕ → ℕ
    local : ∀ q → Prime (base q) → Local q (h q) (H *ᵠ y q)
    bound : ∀ S → Primes S → Unique S → A * budget h S ≤ C
open HeightLe

-- The constant 1 has height at most 1.
one : HeightLe 1 oneᵠᵐ
one = record { H = oneᵠ ; nonzero = λ () ; A = 1 ; arch = NP.≤-refl
  ; h = λ _ → 0 ; local = λ q _ k d → d
  ; bound = λ S _ _ → NP.≤-reflexive (P.trans (NP.*-identityˡ _) (budget-zero S)) }

------------------------------------------------------------------------
-- The calculus

private
  nz-mul : ∀ a b → a ≢ + 0 → b ≢ + 0 → a *ᶻ b ≢ + 0
  nz-mul a b na nb e with NP.m*n≡0⇒m≡0∨n≡0 ∣ a ∣ᶻ (P.trans (P.sym (ZP.∣i*j∣≡∣i∣*∣j∣ a b)) (P.cong ∣_∣ᶻ e))
  ... | inj₁ z = na (ZP.∣i∣≡0⇒i≡0 z)
  ... | inj₂ z = nb (ZP.∣i∣≡0⇒i≡0 z)

  ℤsolve : ∀ a b c d → (a *ᶻ b) *ᶻ (c *ᶻ d) ≡ (a *ᶻ c) *ᶻ (b *ᶻ d)
  ℤsolve a b c d = P.trans (ZP.*-assoc a b (c *ᶻ d))
    (P.trans (P.cong (a *ᶻ_) (P.trans (P.sym (ZP.*-assoc b c d)) (P.trans (P.cong (_*ᶻ d) (ZP.*-comm b c)) (ZP.*-assoc c b d))))
      (P.sym (ZP.*-assoc a c (b *ᶻ d))))

  -- Local depends only on the numerator and denominator.
  local-cong : ∀ q h {z w} → num z ≡ num w → den z ≡ den w → Local q h z → Local q h w
  local-cong q h en ed l = P.subst₂ (λ n d → ∀ k → base q ^ k ∣ d → base q ^ k ∣ base q ^ h * ∣ n ∣ᶻ) en ed l

-- Products: the heights multiply.
mul : ∀ {C C′ y y′} → HeightLe C y → HeightLe C′ y′ → HeightLe (C * C′) (y *ᵠᵐ y′)
mul {C} {C′} {y} {y′} X Y = record
  { H = H X *ᵠ H Y
  ; nonzero = nz-mul (num (H X)) (num (H Y)) (nonzero X) (nonzero Y)
  ; A = A X * A Y
  ; arch = arch-mul {A X} {A Y} (H X) (H Y) (arch X) (arch Y)
  ; h = λ q → h X q + h Y q
  ; local = λ q pp →
      local-cong q (h X q + h Y q) {(H X *ᵠ y q) *ᵠ (H Y *ᵠ y′ q)} {(H X *ᵠ H Y) *ᵠ (y q *ᵠ y′ q)}
        (ℤsolve (num (H X)) (num (y q)) (num (H Y)) (num (y′ q)))
        (swap (den (H X)) (den (y q)) (den (H Y)) (den (y′ q)))
        (local-mul q pp {h X q} {h Y q} (H X *ᵠ y q) (H Y *ᵠ y′ q) (local X q pp) (local Y q pp))
  ; bound = λ S ps us → NP.≤-trans (NP.≤-reflexive (eq S)) (NP.*-mono-≤ (bound X S ps us) (bound Y S ps us))
  }
  where
  eq : ∀ S → (A X * A Y) * budget (λ q → h X q + h Y q) S ≡ (A X * budget (h X) S) * (A Y * budget (h Y) S)
  eq S = P.trans (P.cong ((A X * A Y) *_) (budget-+ (h X) (h Y) S))
    (P.sym (swap (A X) (budget (h X) S) (A Y) (budget (h Y) S)))

-- ‖y′ q‖_p ≤ ‖y q‖_p after any multiplier.
NormLe : Family → Family → Set
NormLe y y′ = ∀ q → Prime (base q) → ∀ H h → Local q h (H *ᵠ y q) → Local q h (H *ᵠ y′ q)

-- Monotonicity in the bound and in the local norms.
mono : ∀ {C C′ y y′} → HeightLe C y → C ≤ C′ → NormLe y y′ → HeightLe C′ y′
mono X le n = record
  { H = H X ; nonzero = nonzero X ; A = A X ; arch = arch X ; h = h X
  ; local = λ q pp → n q pp (H X) (h X q) (local X q pp)
  ; bound = λ S ps us → NP.≤-trans (bound X S ps us) le }

-- Powers: the heights are multiplied by n.
_^ᵠᵐ_ : Family → ℕ → Family
(y ^ᵠᵐ n) q = y q ^ᵠ n

pow : ∀ {C y} → HeightLe C y → ∀ n → HeightLe (C ^ n) (y ^ᵠᵐ n)
pow X zero = one
pow X (suc n) = mul X (pow X n)

-- Finite products.
prod : ∀ {I : Set} (xs : List I) (C : I → ℕ) (y : I → Family) → (∀ i → HeightLe (C i) (y i)) →
  HeightLe (foldr _*_ 1 (map C xs)) (λ q → foldr _*ᵠ_ oneᵠ (map (λ i → y i q) xs))
prod [] C y X = one
prod (i ∷ xs) C y X = mul (X i) (prod xs C y X)

private
  lift-all : ∀ (h : ℕ → ℕ) a (e : ℕ → ℕ) xs → All (λ q → base q ^ e q ∣ base q ^ h q * a) xs →
    All (λ q → base q ^ e q ∣ budget h xs * a) xs
  lift-all h a e [] [] = []
  lift-all h a e (q ∷ xs) (x ∷ xs′) =
    ∣-trans x (P.subst (base q ^ h q * a ∣_) (P.sym (NP.*-assoc (base q ^ h q) (budget h xs) a))
        (*-monoʳ-∣ (base q ^ h q) (n∣m*n (budget h xs) {a})))
    ∷ All.map (λ d → ∣-trans d (*-monoˡ-∣ a (n∣m*n (base q ^ h q) {budget h xs}))) (lift-all h a e xs xs′)

-- The constant 1 has height at least 1 (logarithmic height ≥ 0): the product formula.
nonneg-of-one : ∀ {C} → HeightLe C oneᵠᵐ → 1 ≤ C
nonneg-of-one {C} X with covering-list (den (H X)) {{den-nz (H X)}}
... | S , ps , us , cov = NP.≤-trans (NP.*-cancelʳ-≤ 1 (A X * P) ∣ a ∣ᶻ {{nzA}} step) (bound X S ps us)
  where
  a = num (H X)
  d = den (H X)
  instance nzd : NonZero d
           nzd = den-nz (H X)
  P = budget (h X) S
  posA : 1 ≤ ∣ a ∣ᶻ
  posA = pos a (nonzero X)
    where pos : ∀ a → a ≢ + 0 → 1 ≤ ∣ a ∣ᶻ
          pos (+ 0) ne = ⊥-elim (ne refl)
          pos (+ suc k) _ = ℕ.s≤s z≤n
          pos ℤ.-[1+ k ] _ = ℕ.s≤s z≤n
  nzA : NonZero ∣ a ∣ᶻ
  nzA = ℕ.>-nonZero posA
  nzP : NonZero (P * ∣ a ∣ᶻ)
  nzP = ℕ.>-nonZero (NP.*-mono-≤ (budget-pos (h X) S) posA)
  -- numerators and denominators of H·1 are those of H, up to ·1
  loc : ∀ q → Prime (base q) → ∀ k → base q ^ k ∣ d → base q ^ k ∣ base q ^ h X q * ∣ a ∣ᶻ
  loc q pp k dv = P.subst (base q ^ k ∣_) (P.cong (base q ^ h X q *_) (P.cong ∣_∣ᶻ (ZP.*-identityʳ a)))
    (local X q pp k (P.subst (base q ^ k ∣_) (P.sym (NP.*-identityʳ d)) dv))
  all-loc : All (λ q → base q ^ val q d ∣ base q ^ h X q * ∣ a ∣ᶻ) S
  all-loc = All.map (λ {q} pp → loc q pp (val q d) (Equivalence.from (V.divides⇔ q (V.factorize q d) (val q d)) NP.≤-refl)) ps
  div : d ∣ P * ∣ a ∣ᶻ
  div = P.subst (_∣ P * ∣ a ∣ᶻ) (budget-valuation d S ps us cov)
    (combine-listed (λ q → val q d) ps us (lift-all (h X) ∣ a ∣ᶻ (λ q → val q d) S all-loc))
  step : 1 * ∣ a ∣ᶻ ≤ (A X * P) * ∣ a ∣ᶻ
  step = NP.≤-trans (NP.≤-trans (NP.≤-reflexive (NP.+-identityʳ _)) (arch X))
    (NP.≤-trans (NP.*-monoʳ-≤ (A X) (∣⇒≤ {{nzP}} div)) (NP.≤-reflexive (P.sym (NP.*-assoc (A X) P ∣ a ∣ᶻ))))
