{-# OPTIONS --safe --without-K #-}
-- The sharp trace bound c₁² ≤ n²λ from bounds on the even power sums, over an archimedean
-- discrete ordered field.
--
-- Let P(T) = 1 + c₁T + … + cₙTⁿ (n = m + 1) and suppose |powerSum P (2j)| ≤ C·qʲ for j ≥ 1, with q ≥ 1, C > 0.
-- For ε, δ > 0 and T ∈ ℕ with C·q ≤ T·ε:
--   `sharp-trace-bound`: c₁² ≤ n²(q + ε + δ).
-- Proof. Let C be the companion matrix, so tr C = −c₁ (`trace-companion`). By `growth-fine`,
-- |hₖ| ≤ K·Dᵏ for H = 1/graeffe P, with K = (1+C)ᵀ and D = q + ε. By `even-entry` every entry of C^{2k} is
-- at most A·K·Dᵏ, so ‖C^{2k}v‖² ≤ (n·A·K·Dᵏ)²‖v‖² (`entry-operator`). Bernoulli's inequality
-- D·λᵏ ≥ Dᵏ(D + kδ), λ = D + δ, gives n·A·K·Dᵏ ≤ λᵏ for k ≥ D·n·A·K/δ, chosen by the archimedean property.
-- Then `trace-square-bound` with L = 2k gives (tr C)² ≤ n²λ. No root of P is constructed.
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_)

module Matrix.SharpTraceBound (K : DiscreteOrderedField) where

import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open Facts K
open import Data.Integer.Base using () renaming (+_ to ℤ+)
open import Matrix.Base (CommutativeRing.semiring commutativeRing) using (sum)
open import Algebra.Properties.Monoid.Mult (CommutativeRing.+-monoid commutativeRing) using (_×_)
open import Polynomial.PowerSumRecursion commutativeRing using (powerSum)
open import Polynomial.LogDerivative commutativeRing using (series)
open import Polynomial.Graeffe commutativeRing using (graeffe)
open import Algebra.GraeffeGrowth commutativeRing using (recurrence-shift; b-even)
open import Algebra.GraeffeGrowthBound K using (∣_∣; abs-nonneg; pow-nonneg; ×-nonneg; rmono; cancel-left; module Instances)
open import Matrix.TraceSquareBound K using (_^_; power; apply; norm2; norm2-nonneg; sum-nonneg; trace-square-bound)
open import Matrix.SharpTraceOperator K using (entry-operator)
open import Matrix.Trace (CommutativeRing.commutativeSemiring commutativeRing) using (tr)

------------------------------------------------------------------------
-- Auxiliary inequalities.

^-+ : ∀ x a b → x ^ (a ℕ.+ b) ≡ x ^ a * x ^ b
^-+ x zero b = sym (*-identityˡ _)
^-+ x (suc a) b = trans (cong (x *_) (^-+ x a b)) (sym (*-assoc x (x ^ a) (x ^ b)))

-- D·(D + δ)ᵏ ≥ Dᵏ·(D + kδ).
bernoulli : ∀ {D δ} → 0# ≤ D → 0# ≤ δ → ∀ k → D ^ k * (D + (k × 1#) * δ) ≤ D * (D + δ) ^ k
bernoulli {D} {δ} D≥0 δ≥0 zero = ≤-reflexive (solve 2 (λ D δ → con (ℤ+ 1) :* (D :+ con (ℤ+ 0) :* δ) := D :* con (ℤ+ 1)) refl D δ)
bernoulli {D} {δ} D≥0 δ≥0 (suc k) = ≤-trans step
  (≤-trans (*-mono-nonneg (+-nonneg D≥0 δ≥0) (bernoulli D≥0 δ≥0 k))
    (≤-reflexive (solve 3 (λ D δ y → (D :+ δ) :* (D :* y) := D :* ((D :+ δ) :* y)) refl D δ ((D + δ) ^ k))))
  where
  x = k × 1#
  +-nonneg : ∀ {a b} → 0# ≤ a → 0# ≤ b → 0# ≤ a + b
  +-nonneg a b = subst (_≤ _) (+-identityˡ 0#) (+-mono a b)
  step : D ^ suc k * (D + (1# + x) * δ) ≤ (D + δ) * (D ^ k * (D + x * δ))
  step = diff-nonneg⇒≤ (subst (0# ≤_)
    (solve 4 (λ D δ p x → p :* (x :* δ :* δ) := (D :+ δ) :* (p :* (D :+ x :* δ)) :- D :* p :* (D :+ (con (ℤ+ 1) :+ x) :* δ))
      refl D δ (D ^ k) x)
    (*-nonneg (pow-nonneg k D≥0) (*-nonneg (*-nonneg (×-nonneg k) δ≥0) δ≥0)))

single-le : ∀ {n} (f : Fin n → Carrier) → (∀ i → 0# ≤ f i) → ∀ i → f i ≤ sum f
single-le f h fzero = subst (_≤ f fzero + sum (λ j → f (fsuc j))) (+-identityʳ _) (+-monoʳ-≤ (f fzero) (sum-nonneg _ (λ i → h (fsuc i))))
single-le f h (fsuc i) = ≤-trans (single-le (λ j → f (fsuc j)) (λ j → h (fsuc j)) i)
  (subst (_≤ f fzero + sum (λ j → f (fsuc j))) (+-identityˡ _) (+-monoˡ-≤ (sum (λ j → f (fsuc j))) (h fzero)))

------------------------------------------------------------------------
-- The theorem.

module _ (m : ℕ) (c : ℕ → Carrier) (c0 : c 0 ≡ 1#) where

  open import Matrix.SharpTraceCompanion K m c c0 using (g; trace-companion)
  open import Matrix.Companion commutativeRing m g using (n; C)
  open import Matrix.SharpTraceEven K m c c0 using (P; hP; h; module Bound)

  sharp-trace-bound : (q Cb : Carrier) → 1# ≤ q → 0# < Cb →
    (∀ j → ∣ powerSum P (2 ℕ.* suc j) ∣ ≤ Cb * q ^ suc j) →
    (ε : Carrier) → 0# < ε → (T : ℕ) → Cb * q ≤ (T × 1#) * ε →
    (δ : Carrier) → 0# < δ →
    (∀ x → Σ ℕ (λ k → x ≤ k × 1#)) →
    c 1 * c 1 ≤ sum {n} (λ _ → 1#) * (sum {n} (λ _ → 1#) * (q + ε + δ))
  sharp-trace-bound q Cb q≥1 Cb>0 hyp ε ε>0 T CT δ δ>0 arch =
    subst (_≤ nF * (nF * λ′)) (trans (cong (λ t → t * t) trace-companion) (solve 1 (λ x → :- x :* :- x := x :* x) refl (c 1)))
      (trace-square-bound C λ′ λ>0 (k₀ ℕ.+ suc k₀) operator)
    where
    nF = sum {n} (λ _ → 1#)
    q>0 : 0# < q
    q>0 = <-≤-trans 0<1 q≥1
    D = q + ε
    λ′ = D + δ
    up : ∀ {a x} → 0# ≤ x → a ≤ a + x
    up {a} {x} x≥0 = subst (_≤ a + x) (+-identityʳ a) (+-monoʳ-≤ a x≥0)
    D≥1 : 1# ≤ D
    D≥1 = ≤-trans q≥1 (up (<⇒≤ ε>0))
    D≥0 = ≤-trans 0≤1 D≥1
    D>0 : 0# < D
    D>0 = <-≤-trans 0<1 D≥1
    λ>0 : 0# < λ′
    λ>0 = <-≤-trans D>0 (up (<⇒≤ δ>0))
    Kc = (1# + Cb) ^ T
    Kc≥0 : 0# ≤ Kc
    Kc≥0 = pow-nonneg T (≤-trans 0≤1 (up (<⇒≤ Cb>0)))

    hb : ∀ j → ∣ powerSum (graeffe P) (suc j) ∣ ≤ Cb * q ^ suc j
    hb j = subst (λ t → ∣ t ∣ ≤ Cb * q ^ suc j) (sym (b-even P hP (suc j))) (hyp j)
    module I = Instances h (powerSum (graeffe P)) Cb q Cb>0 q>0
      (recurrence-shift P hP) hb refl
    hbound = I.growth-fine ε ε>0 T CT

    module B a b = Bound Kc D Kc≥0 D≥1 hbound a b
    Atot = sum {n} (λ a → sum {n} (λ b → B.A a b))
    A≤ : ∀ a b → B.A a b ≤ Atot
    A≤ a b = ≤-trans (single-le (λ b′ → B.A a b′) (λ b′ → B.A-nonneg a b′) b)
      (single-le (λ a′ → sum {n} (λ b′ → B.A a′ b′)) (λ a′ → sum-nonneg _ (λ b′ → B.A-nonneg a′ b′)) a)
    Atot≥0 : 0# ≤ Atot
    Atot≥0 = sum-nonneg _ (λ a → sum-nonneg _ (λ b → B.A-nonneg a b))

    -- the number of steps
    x = D * (nF * (Atot * Kc))
    δ⁻¹ = proj₁ (inverse δ (pos⇒≢0 δ>0))
    k₀ = proj₁ (arch (x * δ⁻¹))
    k = suc k₀
    x≤ : x ≤ (k × 1#) * δ
    x≤ = ≤-trans (≤-reflexive (sym (trans (*-assoc x δ⁻¹ δ) (trans (cong (x *_) (trans (*-comm δ⁻¹ δ) (proj₂ (inverse δ (pos⇒≢0 δ>0))))) (*-identityʳ x)))))
      (≤-trans (rmono (<⇒≤ δ>0) (proj₂ (arch (x * δ⁻¹))))
        (rmono (<⇒≤ δ>0) (subst (_≤ k × 1#) (+-identityˡ _) (+-monoˡ-≤ (k₀ × 1#) 0≤1))))

    E = Atot * (Kc * D ^ k)
    nF≥0 : 0# ≤ nF
    nF≥0 = sum-nonneg {n} (λ _ → 1#) (λ _ → 0≤1)
    E≥0 : 0# ≤ E
    E≥0 = *-nonneg Atot≥0 (*-nonneg Kc≥0 (pow-nonneg k D≥0))

    nE≤ : nF * E ≤ λ′ ^ k
    nE≤ = cancel-left D>0 (≤-trans (≤-reflexive (solve 5 (λ D n A K p → D :* (n :* (A :* (K :* p))) := p :* (D :* (n :* (A :* K)))) refl D nF Atot Kc (D ^ k)))
      (≤-trans (*-mono-nonneg (pow-nonneg k D≥0) (≤-trans x≤ (subst (_≤ D + (k × 1#) * δ) (+-identityˡ _) (+-monoˡ-≤ _ D≥0))))
        (bernoulli D≥0 (<⇒≤ δ>0) k)))

    entry : ∀ a b → ∣ power C (k ℕ.+ k) a b ∣ ≤ E
    entry a b = ≤-trans (B.even-entry a b k) (rmono (*-nonneg Kc≥0 (pow-nonneg k D≥0)) (A≤ a b))

    operator : ∀ v → norm2 (apply (power C (suc (k₀ ℕ.+ suc k₀))) v) ≤ λ′ ^ suc (k₀ ℕ.+ suc k₀) * norm2 v
    operator v = ≤-trans (entry-operator (power C (k ℕ.+ k)) E entry v)
      (rmono (norm2-nonneg v) (≤-trans (≤-reflexive (solve 2 (λ n e → n :* (n :* (e :* e)) := n :* e :* (n :* e)) refl nF E))
        (≤-trans (mono2 (*-nonneg nF≥0 E≥0) nE≤) (≤-reflexive (sym (^-+ λ′ k k))))))
      where
      mono2 : ∀ {a b} → 0# ≤ a → a ≤ b → a * a ≤ b * b
      mono2 {a} {b} a≥0 ab = ≤-trans (*-mono-nonneg a≥0 ab) (rmono (≤-trans a≥0 ab) ab)
