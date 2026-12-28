{-# OPTIONS --safe --without-K #-}
-- Product-formula bookkeeping over an ordered commutative ring.
-- For finitely many places v with local terms σ_v and weights w_v, suppose
--   (PF)  Σ σ_v ≤ h + 𝓔,
--   (Div) m κ w_v ≤ σ_v for every v,
--   (Ht)  h ≤ κ (m M + c),
--   (W)   Σ w_v = M + ε.
-- Then κ (m ε − c) ≤ 𝓔.
-- Proof: Σ σ_v ≥ m κ Σ w_v = m κ (M + ε); combine with (PF) and (Ht) and subtract κ (m M + c).
-- Source: T. Eto, "Reading OpenAI's proof of the extended Riemann hypothesis", Prop. 9.1.
-- The paper also assumes w_v > 0, m ≥ 1, c ≥ 0, κ ≥ 0 and an ordered field; the proof uses none of these.
open import Algebra.Bundles using (CommutativeRing)
open import Probability.Order using (Ordered)
module Algebra.ProductFormulaLedger {c ℓ ℓ′} (R : CommutativeRing c ℓ)
  (O : Ordered (CommutativeRing.commutativeSemiring R) ℓ′) where

open CommutativeRing R
open Ordered O
open import Probability.Order (CommutativeRing.commutativeSemiring R) using (module Properties)
open Properties O using (≤-refl; sum-mono)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Algebra.Properties.Semiring.Sum semiring using (sum; *-distribˡ-sum)
open import Ring.IntegerSolver R using (solve; _:+_; _:*_; _:-_; _:=_; :-_; con)

product-formula : ∀ {n} (σ w : Fin n → Carrier) (h E m κ M ε c : Carrier) →
  sum σ ≤ h + E →
  (∀ v → m * κ * w v ≤ σ v) →
  h ≤ κ * (m * M + c) →
  sum w ≈ M + ε →
  κ * (m * ε - c) ≤ E
product-formula σ w h E m κ M ε c pf div ht tot = ≤-trans (≤-reflexive left) (≤-trans (+-mono step ≤-refl) (≤-reflexive right))
  where
  k = κ * (m * M + c)

  -- (m κ)(M + ε) ≤ k + E
  step : (m * κ) * (M + ε) ≤ k + E
  step = ≤-trans (≤-reflexive (trans (*-congˡ (sym tot)) (*-distribˡ-sum (m * κ) w)))
    (≤-trans (sum-mono div) (≤-trans pf (+-mono ht ≤-refl)))

  left : κ * (m * ε - c) ≈ (m * κ) * (M + ε) + (- k)
  left = solve 5 (λ m κ M ε c → κ :* (m :* ε :- c) := (m :* κ) :* (M :+ ε) :+ (:- (κ :* (m :* M :+ c)))) refl m κ M ε c

  right : (k + E) + (- k) ≈ E
  right = solve 2 (λ k E → (k :+ E) :+ (:- k) := E) refl k E
