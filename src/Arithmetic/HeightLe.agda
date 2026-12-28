{-# OPTIONS --safe --without-K #-}
-- A calculus of heights over a finite set of primes, in integer form.
--
-- Fix distinct primes S = qs (`Arithmetic.PrimeBudget`). A fraction z = n / ∏_{q∈S} q^{k_q} has an integer
-- numerator `num z` and a denominator given by the exponent vector `den z`. Its S-adic data are
--   * the absolute value ∣n∣ / ∏ q^{k_q}, and
--   * for q ∈ S, the q-adic bound ‖z‖_q ≤ q^h, which means q^{k_q} ∣ q^h · ∣n∣ (`Local`).
-- A family y assigns a fraction y q to every q ∈ S. `HeightLe C y` says that for some multiplier H ≠ 0
--   * ∣H∣ ≤ A,    * ‖H · y q‖_q ≤ q^{h q} for q ∈ S,    * A · ∏ q^{h q} ≤ C.
-- This is the multiplicative form of "h_∞ + Σ h_q log q ≤ c" with C = exp c.
--
-- Laws:  `mono` (C ≤ C′, and ‖y′‖_q ≤ ‖y‖_q),  `mul` (C · C′),  `prod` (∏ C_i),  `pow` (C^n),
--        `one` (height 1 for the constant 1),
--        `nonneg-of-one`:  HeightLe C 1 → 1 ≤ C  (log-height ≥ 0), by the product formula for H = n/D:
--        D ∣ ∏ q^{h_q} · ∣n∣ (`PrimeBudget.combine-listed`), so ∣n∣ ≤ A · D ≤ A · ∏ q^{h_q} · ∣n∣.
--
-- The restriction to a finite set S of places whose denominators lie in S replaces the families indexed by
-- all primes and all p-adic embeddings ℂ ≃ ℚ̄_p of the source; those need algebraic integers.
-- Source: grh-lean `New.HeightLe.{mono,mul,prod,pow,nonneg_of_one}` (New/Reduction/Lattices/Heights.lean);
-- Bombieri–Gubler, Heights in Diophantine Geometry, ch. 1.
open import Data.List.Base using (List)
open import Data.Nat.Base using (ℕ)
open import Arithmetic.PrimeBudget using (Primes)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)

module Arithmetic.HeightLe (qs : List ℕ) (ps : Primes qs) (us : Unique qs) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; z≤n; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; ∣-trans; ∣⇒≤; 1∣_; m∣m*n; n∣m*n; *-monoʳ-∣; *-monoˡ-∣)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣) renaming (_*_ to _*ᶻ_)
import Data.Integer.Properties as ZP
open import Data.List.Base using (_∷_; []; map; foldr)
open import Data.List.Relation.Unary.All as All using (All; _∷_; [])
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Arithmetic.PrimeBudget using (base; budget; combine-listed)
open +-*-Solver

------------------------------------------------------------------------
-- Budgets

budget-+ : ∀ e f xs → budget (λ q → e q + f q) xs ≡ budget e xs * budget f xs
budget-+ e f [] = refl
budget-+ e f (q ∷ xs) = P.trans (P.cong₂ _*_ (NP.^-distribˡ-+-* (base q) (e q) (f q)) (budget-+ e f xs))
  (solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl (base q ^ e q) (base q ^ f q) (budget e xs) (budget f xs))

budget-zero : ∀ xs → budget (λ _ → 0) xs ≡ 1
budget-zero [] = refl
budget-zero (q ∷ xs) = P.trans (NP.*-identityˡ _) (budget-zero xs)

budget-pos : ∀ e xs → 1 ≤ budget e xs
budget-pos e [] = NP.≤-refl
budget-pos e (q ∷ xs) = NP.*-mono-≤ (NP.m^n>0 (base q) (e q)) (budget-pos e xs)
  where instance _ : NonZero (base q)
                 _ = _

------------------------------------------------------------------------
-- Fractions with denominators supported on S, and their local bounds

record Frac : Set where
  constructor _/_
  field num : ℤ
        den : ℕ → ℕ
open Frac

infixl 7 _*ᶠ_
_*ᶠ_ : Frac → Frac → Frac
(a / k) *ᶠ (b / l) = (a *ᶻ b) / (λ q → k q + l q)

oneᶠ : Frac
oneᶠ = (+ 1) / λ _ → 0

_^ᶠ_ : Frac → ℕ → Frac
z ^ᶠ zero = oneᶠ
z ^ᶠ suc n = z *ᶠ (z ^ᶠ n)

-- ‖n / q^k · …‖_q ≤ q^h, in terms of the numerator ∣n∣ and the exponent k of q in the denominator.
Local : ℕ → ℕ → Frac → Set
Local q h z = base q ^ den z q ∣ base q ^ h * ∣ num z ∣

-- ∣num z∣ ≤ A · D(z).
Arch : ℕ → Frac → Set
Arch A z = ∣ num z ∣ ≤ A * budget (den z) qs

*-mono-∣ : ∀ {m n o p} → m ∣ n → o ∣ p → m * o ∣ n * p
*-mono-∣ {n = n} {o} x y = ∣-trans (*-monoˡ-∣ o x) (*-monoʳ-∣ n y)

local-mul : ∀ q {h h′} z w → Local q h z → Local q h′ w → Local q (h + h′) (z *ᶠ w)
local-mul q {h} {h′} (a / k) (b / l) x y =
  P.subst₂ _∣_ (P.sym (NP.^-distribˡ-+-* (base q) (k q) (l q))) (P.sym rhs) (*-mono-∣ x y)
  where
  rhs : base q ^ (h + h′) * ∣ a *ᶻ b ∣ ≡ (base q ^ h * ∣ a ∣) * (base q ^ h′ * ∣ b ∣)
  rhs = P.trans (P.cong₂ _*_ (NP.^-distribˡ-+-* (base q) h h′) (ZP.∣i*j∣≡∣i∣*∣j∣ a b))
    (solve 4 (λ x y a b → (x :* y) :* (a :* b) := (x :* a) :* (y :* b)) refl (base q ^ h) (base q ^ h′) ∣ a ∣ ∣ b ∣)

arch-mul : ∀ {A A′} z w → Arch A z → Arch A′ w → Arch (A * A′) (z *ᶠ w)
arch-mul {A} {A′} (a / k) (b / l) x y =
  NP.≤-trans (NP.≤-reflexive (ZP.∣i*j∣≡∣i∣*∣j∣ a b)) (NP.≤-trans (NP.*-mono-≤ x y) (NP.≤-reflexive eq))
  where
  eq : (A * budget k qs) * (A′ * budget l qs) ≡ (A * A′) * budget (λ q → k q + l q) qs
  eq = P.trans (solve 4 (λ A B A′ C → (A :* B) :* (A′ :* C) := (A :* A′) :* (B :* C)) refl A (budget k qs) A′ (budget l qs))
    (P.cong ((A * A′) *_) (P.sym (budget-+ k l qs)))

------------------------------------------------------------------------
-- Heights

Family : Set
Family = ℕ → Frac

_*ᶠᵐ_ : Family → Family → Family
(y *ᶠᵐ y′) q = y q *ᶠ y′ q

oneᶠᵐ : Family
oneᶠᵐ _ = oneᶠ

record HeightLe (C : ℕ) (y : Family) : Set where
  field
    H : Frac
    nonzero : num H ≢ + 0
    A : ℕ
    arch : Arch A H
    h : ℕ → ℕ
    local : All (λ q → Local q (h q) (H *ᶠ y q)) qs
    bound : A * budget h qs ≤ C
open HeightLe

-- The constant 1 has height at most 1.
one : HeightLe 1 oneᶠᵐ
one = record { H = oneᶠ ; nonzero = λ () ; A = 1 ; arch = NP.≤-reflexive (P.sym (P.trans (NP.+-identityʳ _) (budget-zero qs)))
  ; h = λ _ → 0 ; local = all-local qs ; bound = NP.≤-reflexive (P.trans (NP.*-identityˡ _) (budget-zero qs)) }
  where
  all-local : ∀ xs → All (λ q → Local q 0 (oneᶠ *ᶠ oneᶠ)) xs
  all-local [] = []
  all-local (q ∷ xs) = (1∣ _) ∷ all-local xs

------------------------------------------------------------------------
-- The calculus

private
  local-cong : ∀ q h {z w} → num z ≡ num w → den z q ≡ den w q → Local q h z → Local q h w
  local-cong q h en ed l = P.subst₂ (λ n d → base q ^ d ∣ base q ^ h * ∣ n ∣) en ed l

  ℤsolve : ∀ a b c d → (a *ᶻ b) *ᶻ (c *ᶻ d) ≡ (a *ᶻ c) *ᶻ (b *ᶻ d)
  ℤsolve a b c d = P.trans (ZP.*-assoc a b (c *ᶻ d))
    (P.trans (P.cong (a *ᶻ_) (P.trans (P.sym (ZP.*-assoc b c d)) (P.trans (P.cong (_*ᶻ d) (ZP.*-comm b c)) (ZP.*-assoc c b d))))
      (P.sym (ZP.*-assoc a c (b *ᶻ d))))

  swap-den : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap-den = solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl

  nz-mul : ∀ a b → a ≢ + 0 → b ≢ + 0 → a *ᶻ b ≢ + 0
  nz-mul a b na nb e with NP.m*n≡0⇒m≡0∨n≡0 ∣ a ∣ (P.trans (P.sym (ZP.∣i*j∣≡∣i∣*∣j∣ a b)) (P.cong ∣_∣ e))
  ... | inj₁ z = na (ZP.∣i∣≡0⇒i≡0 z)
  ... | inj₂ z = nb (ZP.∣i∣≡0⇒i≡0 z)

  all-zip : ∀ {P Q R : ℕ → Set} xs → All P xs → All Q xs → (∀ {q} → P q → Q q → R q) → All R xs
  all-zip [] [] [] f = []
  all-zip (x ∷ xs) (p ∷ ps) (q ∷ qs) f = f p q ∷ all-zip xs ps qs f

-- Products: the heights multiply.
mul : ∀ {C C′ y y′} → HeightLe C y → HeightLe C′ y′ → HeightLe (C * C′) (y *ᶠᵐ y′)
mul {C} {C′} {y} {y′} X Y = record
  { H = H X *ᶠ H Y
  ; nonzero = nz-mul (num (H X)) (num (H Y)) (nonzero X) (nonzero Y)
  ; A = A X * A Y
  ; arch = arch-mul {A X} {A Y} (H X) (H Y) (arch X) (arch Y)
  ; h = λ q → h X q + h Y q
  ; local = all-zip {λ q → Local q (h X q) (H X *ᶠ y q)} {λ q → Local q (h Y q) (H Y *ᶠ y′ q)}
      {λ q → Local q (h X q + h Y q) ((H X *ᶠ H Y) *ᶠ (y q *ᶠ y′ q))} qs (local X) (local Y) (λ {q} lx ly →
      local-cong q (h X q + h Y q) {(H X *ᶠ y q) *ᶠ (H Y *ᶠ y′ q)} {(H X *ᶠ H Y) *ᶠ (y q *ᶠ y′ q)} (ℤsolve (num (H X)) (num (y q)) (num (H Y)) (num (y′ q)))
        (swap-den (den (H X) q) (den (y q) q) (den (H Y) q) (den (y′ q) q))
        (local-mul q {h X q} {h Y q} (H X *ᶠ y q) (H Y *ᶠ y′ q) lx ly))
  ; bound = NP.≤-trans (NP.≤-reflexive eq) (NP.*-mono-≤ (bound X) (bound Y))
  }
  where
  eq : (A X * A Y) * budget (λ q → h X q + h Y q) qs ≡ (A X * budget (h X) qs) * (A Y * budget (h Y) qs)
  eq = P.trans (P.cong ((A X * A Y) *_) (budget-+ (h X) (h Y) qs))
    (P.sym (solve 4 (λ A B A′ C → (A :* B) :* (A′ :* C) := (A :* A′) :* (B :* C)) refl (A X) (budget (h X) qs) (A Y) (budget (h Y) qs)))

-- ‖y′ q‖_q ≤ ‖y q‖_q after any multiplier.
NormLe : Family → Family → Set
NormLe y y′ = ∀ q H h → Local q h (H *ᶠ y q) → Local q h (H *ᶠ y′ q)

-- Monotonicity in the bound and in the local norms.
mono : ∀ {C C′ y y′} → HeightLe C y → C ≤ C′ → NormLe y y′ → HeightLe C′ y′
mono {y = y} {y′} X le n = record
  { H = H X ; nonzero = nonzero X ; A = A X ; arch = arch X ; h = h X
  ; local = all-zip qs (local X) (all-self qs) (λ {q} lx _ → n q (H X) (h X q) lx)
  ; bound = NP.≤-trans (bound X) le }
  where
  all-self : ∀ xs → All (λ _ → ⊤) xs
  all-self [] = []
  all-self (_ ∷ xs) = tt ∷ all-self xs

-- Powers: the heights are multiplied by n.
_^ᶠᵐ_ : Family → ℕ → Family
(y ^ᶠᵐ n) q = y q ^ᶠ n

pow : ∀ {C y} → HeightLe C y → ∀ n → HeightLe (C ^ n) (y ^ᶠᵐ n)
pow X zero = one
pow X (suc n) = mul X (pow X n)

-- Finite products.
prod : ∀ {I : Set} (xs : List I) (C : I → ℕ) (y : I → Family) → (∀ i → HeightLe (C i) (y i)) →
  HeightLe (foldr _*_ 1 (map C xs)) (λ q → foldr _*ᶠ_ oneᶠ (map (λ i → y i q) xs))
prod [] C y X = one
prod (i ∷ xs) C y X = mul (X i) (prod xs C y X)

-- The constant 1 has height at least 1 (logarithmic height ≥ 0): the product formula.
nonneg-of-one : ∀ {C} → HeightLe C oneᶠᵐ → 1 ≤ C
nonneg-of-one {C} X = NP.≤-trans (NP.*-cancelʳ-≤ 1 (A X * P) ∣ a ∣ {{nzA}} step) (bound X)
  where
  a = num (H X)
  P = budget (h X) qs
  D = budget (den (H X)) qs
  posA : 1 ≤ ∣ a ∣
  posA = pos a (nonzero X)
    where pos : ∀ a → a ≢ + 0 → 1 ≤ ∣ a ∣
          pos (+ 0) ne = ⊥-elim (ne refl)
          pos (+ suc k) _ = ℕ.s≤s z≤n
          pos ℤ.-[1+ k ] _ = ℕ.s≤s z≤n
  nzA : NonZero ∣ a ∣
  nzA = ℕ.>-nonZero posA
  nzP : NonZero (P * ∣ a ∣)
  nzP = ℕ.>-nonZero (NP.*-mono-≤ (budget-pos (h X) qs) posA)
  lift : ∀ xs → All (λ q → base q ^ den (H X) q ∣ base q ^ h X q * ∣ a ∣) xs →
    All (λ q → base q ^ den (H X) q ∣ budget (h X) xs * ∣ a ∣) xs
  lift [] [] = []
  lift (q ∷ xs) (x ∷ xs′) = ∣-trans x (P.subst (base q ^ h X q * ∣ a ∣ ∣_) (P.sym (NP.*-assoc (base q ^ h X q) (budget (h X) xs) ∣ a ∣))
        (*-monoʳ-∣ (base q ^ h X q) (n∣m*n (budget (h X) xs) {∣ a ∣})))
    ∷ All.map (λ d → ∣-trans d (*-monoˡ-∣ ∣ a ∣ (n∣m*n (base q ^ h X q) {budget (h X) xs}))) (lift xs xs′)
  loc : All (λ q → base q ^ den (H X) q ∣ base q ^ h X q * ∣ a ∣) qs
  loc = All.map (λ {q} l → local-cong q (h X q) {H X *ᶠ oneᶠᵐ q} {H X} (ZP.*-identityʳ a) (NP.+-identityʳ _) l) (local X)
  div : D ∣ P * ∣ a ∣
  div = combine-listed (den (H X)) ps us (lift qs loc)
  step : 1 * ∣ a ∣ ≤ (A X * P) * ∣ a ∣
  step = NP.≤-trans (NP.≤-trans (NP.≤-reflexive (NP.+-identityʳ _)) (arch X))
    (NP.≤-trans (NP.*-monoʳ-≤ (A X) (∣⇒≤ {{nzP}} div)) (NP.≤-reflexive (P.sym (NP.*-assoc (A X) P ∣ a ∣))))
