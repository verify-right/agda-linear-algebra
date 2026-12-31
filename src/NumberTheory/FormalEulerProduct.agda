{-# OPTIONS --safe --without-K #-}
-- The formal Euler product Z(T) = ∏_{d≥1} (1 − Tᵈ)^(−B_d), truncated at degree M.
--
-- The coefficients live in a commutative ring R; a series modulo T^(M+1) is a polynomial up to `_≈[ suc M ]_`.
-- `zeta B` is the product of the geometric series 1/(1 − Tᵈ), B d times each, for d = 1, …, M.
-- With N_n = Σ_{d∣n} d·B_d (`pointCount`):
--   `zeta-constant`:    Z(0) = 1;
--   `zeta-logD`:        T·Z′ ≡ Z·Σ N_n Tⁿ (the logarithmic derivative of Z is the series of point counts);
--   `zeta-recurrence`:  n·z_n = Σ_{k=1}^{n} N_k z_{n−k} for n ≤ M, stated as a coefficient of Z·Σ N_k Tᵏ;
--   `zeta-determined`:  if (n+1)·x = (n+1)·y implies x = y, then a series with constant term 1 and the same
--                       logarithmic derivative is Z. So N_1, …, N_M determine z_0, …, z_M.
-- The B_d may be the closed-point counts of a Frobenius set (`NumberTheory.FrobeniusSet.fixed-count`). No statement
-- here says that Z is rational.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Chapter 6, §4; M. Mustață, Zeta Functions in
--   Algebraic Geometry, Proposition 2.7 (Euler product), https://public.websites.umich.edu/~mmustata/zeta_book.pdf.
open import Algebra.Bundles using (CommutativeRing)
module NumberTheory.FormalEulerProduct {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s; NonZero)
import Data.Nat.Properties as NP
import Data.Sum.Base
open import Data.Nat.Divisibility using (_∣_; _∣?_; _∣0; ∣⇒≤; ∣m∣n⇒∣m+n; ∣m+n∣m⇒∣n; ∣-refl)
open import Data.List.Base using ([])
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation using (contradiction)
import Relation.Binary.PropositionalEquality.Core as ≡
open import Polynomial.ListRing R
  using (Poly; coeff; const; _+ₚ_; _*ₚ_; hd; at; coeff-+; coeff-·; *-const)
import Polynomial.ListRing R as L
open import Polynomial.ListTruncated R
open import Polynomial.PowerSumRecursion R using (hd-*)
open import Polynomial.LogDerivative R
open import NumberTheory.DivisorMobius using (Σ≤; divisorSum; restrict; restrict-yes; restrict-no)
open CommutativeRing R hiding (zero)
open import Algebra.Properties.Monoid.Mult +-monoid using (_×_; ×-congʳ; ×-homo-+; ×-assocˡ)
open import Algebra.Properties.Semiring.Mult semiring using (×-assoc-*; ×1-homo-*)
import Relation.Binary.Reasoning.Setoid setoid as ≈-Reasoning

-- N_n = Σ_{d∣n} d·B_d.
pointCount : (ℕ → ℕ) → ℕ → ℕ
pointCount B n = divisorSum n (λ d → d ℕ.* B d)

module Degree (M : ℕ) where

  open Truncation (suc M) public

  -- ∏_{d ≤ k} (1 − Tᵈ)^(−B d).
  euler : (ℕ → ℕ) → ℕ → Poly
  euler B zero = const 1#
  euler B (suc k) = euler B k *ₚ power (geometric (suc k)) (B (suc k))

  zeta : (ℕ → ℕ) → Poly
  zeta B = euler B M

  -- Σ_{n ≤ M} (a n × 1)·Tⁿ.
  countSeries : (ℕ → ℕ) → Poly
  countSeries a = series (suc M) (λ n → a n × 1#)

  private
    exponent : (ℕ → ℕ) → ℕ → Poly
    exponent B zero = []
    exponent B (suc k) = exponent B k +ₚ multiple (B (suc k)) (lambert (suc k))

    logD-euler : ∀ B k → LogD (euler B k) (exponent B k)
    logD-euler B zero = logD-one
    logD-euler B (suc k) = logD-* {euler B k} {power (geometric (suc k)) (B (suc k))}
      {exponent B k} {multiple (B (suc k)) (lambert (suc k))} (logD-euler B k)
      (logD-power {geometric (suc k)} {lambert (suc k)} (B (suc k)) (logD-geometric (suc k)))

    restrict-id : ℕ → ℕ → ℕ
    restrict-id n = restrict n (λ e → e)

    -- The coefficient of Tⁿ in d·Tᵈ/(1 − Tᵈ) is d if d ∣ n and n ≥ 1, else 0.
    lambertTerm : ℕ → ℕ → ℕ
    lambertTerm zero _ = 0
    lambertTerm n@(suc _) d = restrict-id n d

    coeff-lambert : ∀ d n → n < suc M → coeff (lambert (suc d)) n ≈ lambertTerm n (suc d) × 1#
    coeff-lambert d n n<N = trans (at (L.≈-trans (L.*-comm (const (suc d × 1#)) shifted)
        (*-const shifted (suc d × 1#))) n)
      (trans (coeff-· (suc d × 1#) shifted n)
      (trans (*-congˡ (at (Xpow-* (suc d) (geometric (suc d))) n)) (value n n<N)))
      where
      shifted = Xpow (suc d) *ₚ geometric (suc d)
      low-case : ∀ n → n < suc d → (suc d × 1#) * coeff (shift (suc d) (geometric (suc d))) n ≈ 0#
      low-case n n<d = trans (*-congˡ (coeff-shift-below (suc d) (geometric (suc d)) n n<d)) (zeroʳ _)
      value : ∀ n → n < suc M →
        (suc d × 1#) * coeff (shift (suc d) (geometric (suc d))) n ≈ lambertTerm n (suc d) × 1#
      value zero _ = low-case 0 (s≤s z≤n)
      value (suc n) n<N with suc d NP.≤? suc n
      ... | no d≰ = trans (low-case (suc n) (NP.≰⇒> d≰))
        (sym (reflexive (≡.cong (_× 1#) (restrict-no (suc n) (λ e → e) λ d∣ → d≰ (∣⇒≤ d∣)))))
      ... | yes d≤ = trans (*-congˡ (trans (coeff-shift-above (suc d) (geometric (suc d)) (suc n) d≤)
            (coeff-series (suc M) (λ m → indicator (suc d ∣? m)) (suc n ℕ.∸ suc d) (NP.≤-<-trans (NP.m∸n≤m (suc n) (suc d)) n<N))))
          (by (suc d ∣? (suc n ℕ.∸ suc d)))
        where
        back : suc d ℕ.+ (suc n ℕ.∸ suc d) ≡.≡ suc n
        back = NP.m+[n∸m]≡n d≤
        by : (x : Dec (suc d ∣ (suc n ℕ.∸ suc d))) →
             (suc d × 1#) * indicator x ≈ restrict-id (suc n) (suc d) × 1#
        by (yes p) = trans (*-identityʳ _) (sym (reflexive (≡.cong (_× 1#)
          (restrict-yes (suc n) (λ e → e) (≡.subst (suc d ∣_) back (∣m∣n⇒∣m+n ∣-refl p))))))
        by (no ¬p) = trans (zeroʳ _) (sym (reflexive (≡.cong (_× 1#)
          (restrict-no (suc n) (λ e → e) λ q → ¬p (∣m+n∣m⇒∣n (≡.subst (suc d ∣_) (≡.sym back) q) ∣-refl)))))

    coeff-exponent-zero : ∀ B k → coeff (exponent B k) 0 ≈ 0#
    coeff-exponent-zero B zero = refl
    coeff-exponent-zero B (suc k) = trans (coeff-+ (exponent B k) (multiple (B (suc k)) (lambert (suc k))) 0)
      (trans (+-cong (coeff-exponent-zero B k) (trans (coeff-multiple (B (suc k)) (lambert (suc k)) 0)
        (trans (×-congʳ (B (suc k)) (coeff-lambert k 0 (s≤s z≤n))) (zeros (B (suc k))))))
        (+-identityˡ 0#))
      where
      zeros : ∀ m → m × 0# ≈ 0#
      zeros zero = refl
      zeros (suc m) = trans (+-identityˡ _) (zeros m)

    restrict-scale : ∀ (B : ℕ → ℕ) n d → B d ℕ.* restrict-id n d ≡.≡ restrict n (λ e → e ℕ.* B e) d
    restrict-scale B n d with d ∣? n
    ... | yes _ = NP.*-comm (B d) d
    ... | no _ = NP.*-zeroʳ (B d)

    coeff-exponent-suc : ∀ B n → suc n < suc M → ∀ k →
      coeff (exponent B k) (suc n) ≈ Σ≤ k (restrict (suc n) (λ d → d ℕ.* B d)) × 1#
    coeff-exponent-suc B n n<N zero = refl
    coeff-exponent-suc B n n<N (suc k) =
      trans (coeff-+ (exponent B k) (multiple (B (suc k)) (lambert (suc k))) (suc n))
      (trans (+-cong (coeff-exponent-suc B n n<N k) term)
        (sym (×-homo-+ 1# (Σ≤ k (restrict (suc n) (λ d → d ℕ.* B d))) _)))
      where
      term : coeff (multiple (B (suc k)) (lambert (suc k))) (suc n) ≈
             restrict (suc n) (λ d → d ℕ.* B d) (suc k) × 1#
      term = trans (coeff-multiple (B (suc k)) (lambert (suc k)) (suc n))
        (trans (×-congʳ (B (suc k)) (coeff-lambert k (suc n) n<N))
        (trans (×-assocˡ 1# (B (suc k)) _) (reflexive (≡.cong (_× 1#) (restrict-scale B (suc n) (suc k))))))

    -- Divisors of n are at most n.
    stable : ∀ n f k → suc n ≤ k → Σ≤ k (restrict (suc n) f) ≡.≡ Σ≤ (suc n) (restrict (suc n) f)
    stable n f (suc k) n≤ with NP.m≤n⇒m<n∨m≡n n≤
    ... | Data.Sum.Base.inj₂ ≡.refl = ≡.refl
    ... | Data.Sum.Base.inj₁ (s≤s n<k) = ≡.trans
      (≡.cong₂ ℕ._+_ (stable n f k n<k) (restrict-no (suc n) f λ d∣ → NP.<⇒≱ (s≤s n<k) (∣⇒≤ d∣)))
      (NP.+-identityʳ _)

    exponent-counts : ∀ B → exponent B M ≈[ suc M ] countSeries (pointCount B)
    exponent-counts B = agree λ n n<N → trans (value n n<N) (sym (coeff-series (suc M) (λ m → pointCount B m × 1#) n n<N))
      where
      value : ∀ n → n < suc M → coeff (exponent B M) n ≈ pointCount B n × 1#
      value zero _ = coeff-exponent-zero B M
      value (suc n) n<N = trans (coeff-exponent-suc B n n<N M)
        (reflexive (≡.cong (_× 1#) (stable n _ M (NP.≤-pred n<N))))

  zeta-logD : ∀ B → LogD (zeta B) (countSeries (pointCount B))
  zeta-logD B = logD-cong {zeta B} {zeta B} {exponent B M} {countSeries (pointCount B)}
    refl′ (exponent-counts B) (logD-euler B M)

  private
    hd-power : ∀ s m → hd s ≈ 1# → hd (power s m) ≈ 1#
    hd-power s zero h = refl
    hd-power s (suc m) h = hd-* s (power s m) h (hd-power s m h)

    hd-euler : ∀ B k → hd (euler B k) ≈ 1#
    hd-euler B zero = refl
    hd-euler B (suc k) = hd-* (euler B k) (power (geometric (suc k)) (B (suc k))) (hd-euler B k)
      (hd-power (geometric (suc k)) (B (suc k)) (first (suc k ∣? 0)))
      where
      first : (x : Dec (suc k ∣ 0)) → indicator x ≈ 1#
      first (yes _) = refl
      first (no ¬p) = contradiction (suc k ∣0) ¬p

  coeff-head : ∀ s → coeff s 0 ≈ hd s
  coeff-head s = trans (at (L.split s) 0) refl

  zeta-constant : ∀ B → coeff (zeta B) 0 ≈ 1#
  zeta-constant B = trans (coeff-head (zeta B)) (hd-euler B M)

  zeta-recurrence : ∀ B n → n ≤ M → n × coeff (zeta B) n ≈ coeff (zeta B *ₚ countSeries (pointCount B)) n
  zeta-recurrence B n n≤M =
    logD-recurrence {zeta B} {countSeries (pointCount B)} (zeta-logD B) n (s≤s n≤M)

  zeta-determined : (∀ n x y → suc n × x ≈ suc n × y → x ≈ y) →
    ∀ B s → coeff s 0 ≈ 1# → LogD s (countSeries (pointCount B)) → s ≈[ suc M ] zeta B
  zeta-determined torsion-free B s s0 ls =
    logD-determines torsion-free {s} {zeta B} {countSeries (pointCount B)} refl ls (zeta-logD B)
      (trans s0 (sym (zeta-constant B)))
