{-# OPTIONS --safe --without-K #-}
-- Consequences of a supplied rational form Z = P/Q of the formal Euler product.
--
-- Hypotheses: P(0) = Q(0) = 1 and Z·Q ≡ P modulo T^(M+1), where Z = `zeta B`. Rationality is assumed, not proved;
-- the module says nothing about which B have it. Write a_n(P) = `powerSum P n` (`Polynomial.PowerSumRecursion`,
-- P·Σ a_n Tⁿ = −T·P′) and N_n = Σ_{d∣n} d·B_d. For n ≤ M:
--   `rational-counts`:     a_n(P) + N_n = a_n(Q), that is, N_n = a_n(Q) − a_n(P);
--   `zeta-recurrence-rational`: the coefficients z of Z satisfy (Q ⊛ z)_n = p_n, a linear recurrence once n > deg P;
--   `counts-recurrence`:   (P·Q ⊛ N)_n = (P′·Q − P·Q′)·T in degree n, a linear recurrence once n > deg P + deg Q;
--   `rational-graeffe`:    a_n(G P) + N_{2n} = a_n(G Q) for 2n ≤ M, with G the Graeffe step
--                          (`Polynomial.Graeffe`): G P and G Q give the even-indexed counts.
-- For reciprocal roots, P = ∏(1 − β_j T) and Q = ∏(1 − α_i T), `Polynomial.PowerSumRecursion.powerSum-factors`
-- turns `rational-counts` into N_n = Σ α_i^n − Σ β_j^n.
-- Reference: R. P. Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., 2012, Theorem 4.1.1 and Section 4.7,
--   https://math.mit.edu/~rstan/ec/ec1.pdf.
open import Algebra.Bundles using (CommutativeRing)
module NumberTheory.FormalZetaRational {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Polynomial.ListRing R using (Poly; coeff; _+ₚ_; _*ₚ_; -ₚ_; hd; at; coeff-+; coeff-neg)
import Polynomial.ListRing R as L
open import Polynomial.ListTruncated R
open import Polynomial.PowerSumRecursion R
  using (powerSum; _⊛_; ⊛-coeff; ⊛-local; ⊛-assoc; ⊛-+ˢ; ⊛-negˢ; ⊛-congˢ; ⊛-congᵖ; logDerivative; θ)
open import Polynomial.Graeffe R using (graeffe; powerSum-graeffe)
open import Polynomial.LogDerivative R using (coeff-series)
open import NumberTheory.FormalEulerProduct R
open CommutativeRing R hiding (zero)
open import Algebra.Properties.Monoid.Mult +-monoid using (_×_)
open import Algebra.Properties.Ring ring using (-‿involutive)
import Relation.Binary.Reasoning.Setoid setoid as ≈-Reasoning

module Rational (M : ℕ) (B : ℕ → ℕ) (p q : Poly) (p0 : hd p ≈ 1#) (q0 : hd q ≈ 1#)
  (rational : Degree.zeta M B *ₚ q ≈[ suc M ] p) where

  open Degree M

  -- N_n as an element of R.
  N : ℕ → Carrier
  N n = pointCount B n × 1#

  rational-counts : ∀ n → n ≤ M → powerSum p n + N n ≈ powerSum q n
  rational-counts n n≤M = trans (+-congˡ (sym (coeff-series (suc M) N n (s≤s n≤M))))
    (logD-rational {zeta B} {p} {q} {countSeries (pointCount B)} p0 q0 rational (zeta-logD B) n (s≤s n≤M))

  zeta-recurrence-rational : ∀ n → n ≤ M → (q ⊛ coeff (zeta B)) n ≈ coeff p n
  zeta-recurrence-rational n n≤M = trans (⊛-coeff q (zeta B) n)
    (trans (at (L.*-comm q (zeta B)) n) (low rational n (s≤s n≤M)))

  counts-recurrence : ∀ n → n ≤ M →
    ((p *ₚ q) ⊛ N) n ≈ coeff (θ p *ₚ q +ₚ (-ₚ (p *ₚ θ q))) n
  counts-recurrence n n≤M = begin
    ((p *ₚ q) ⊛ N) n
      ≈⟨ ⊛-local (p *ₚ q) n (λ m m≤n → difference m (NP.≤-trans m≤n n≤M)) ⟩
    ((p *ₚ q) ⊛ (λ m → powerSum q m + - powerSum p m)) n
      ≈⟨ ⊛-+ˢ (p *ₚ q) (powerSum q) (λ m → - powerSum p m) n ⟩
    ((p *ₚ q) ⊛ powerSum q) n + ((p *ₚ q) ⊛ (λ m → - powerSum p m)) n
      ≈⟨ +-cong (part p q q0) (trans (⊛-negˢ (p *ₚ q) (powerSum p) n)
           (-‿cong (trans (⊛-congᵖ (powerSum p) (L.*-comm p q) n) (part q p p0)))) ⟩
    - coeff (p *ₚ θ q) n + - (- coeff (q *ₚ θ p) n)
      ≈⟨ +-comm _ _ ⟩
    - (- coeff (q *ₚ θ p) n) + - coeff (p *ₚ θ q) n
      ≈⟨ +-cong (trans (-‿involutive _) (at (L.*-comm q (θ p)) n)) (sym (coeff-neg (p *ₚ θ q) n)) ⟩
    coeff (θ p *ₚ q) n + coeff (-ₚ (p *ₚ θ q)) n
      ≈⟨ sym (coeff-+ (θ p *ₚ q) (-ₚ (p *ₚ θ q)) n) ⟩
    coeff (θ p *ₚ q +ₚ (-ₚ (p *ₚ θ q))) n ∎
    where
    open ≈-Reasoning
    difference : ∀ m → m ≤ M → N m ≈ powerSum q m + - powerSum p m
    difference m m≤M = begin
      N m                                        ≈⟨ sym (+-identityˡ _) ⟩
      0# + N m                                   ≈⟨ +-congʳ (sym (-‿inverseˡ _)) ⟩
      (- powerSum p m + powerSum p m) + N m      ≈⟨ +-assoc _ _ _ ⟩
      - powerSum p m + (powerSum p m + N m)      ≈⟨ +-congˡ (rational-counts m m≤M) ⟩
      - powerSum p m + powerSum q m              ≈⟨ +-comm _ _ ⟩
      powerSum q m + - powerSum p m              ∎
    part : ∀ u v → hd v ≈ 1# → ((u *ₚ v) ⊛ powerSum v) n ≈ - coeff (u *ₚ θ v) n
    part u v h = trans (⊛-assoc u v (powerSum v) n) (trans (⊛-congˢ u (logDerivative v h) n)
      (trans (⊛-negˢ u (coeff (θ v)) n) (-‿cong (⊛-coeff u (θ v) n))))

  rational-graeffe : ∀ n → 2 ℕ.* n ≤ M →
    powerSum (graeffe p) n + N (2 ℕ.* n) ≈ powerSum (graeffe q) n
  rational-graeffe n h = trans (+-congʳ (powerSum-graeffe p p0 n))
    (trans (rational-counts (2 ℕ.* n) h) (sym (powerSum-graeffe q q0 n)))
