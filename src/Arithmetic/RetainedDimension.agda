{-# OPTIONS --safe --without-K #-}
-- The dimension count s ≥ (1 − ε²) r in the proof of Theorem 2.1 of
-- "Arithmetic tensor geometry"
-- (https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf,
-- §2, paragraph "Rank of the perturbed block"), with denominators
-- cleared.
--
-- Setting. B = Iᵣ − E₀ has rank s and kernel dimension k, so
-- s + k = r. The tolerance is ε = u/v and E₀ has denominator d, so
-- E = d·E₀ is an integer matrix with
--   energy E = d² ‖E₀‖²_F ≤ ε² d² r,  i.e.  v² · energy E ≤ u² · d² · r.
-- E₀ is the identity on ker B, so with K = d·P for the orthogonal
-- projector P onto ker B, `Integer.Retention.retention`
-- (https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/Retention.agda)
-- gives d² · k ≤ energy E. Combining the two bounds,
--   d² · v² · k ≤ v² · energy E ≤ d² · u² · r,
-- and cancelling d² > 0 gives v² k ≤ u² r. Adding v² s to both sides
-- gives v² r ≤ v² s + u² r, which is s ≥ (1 − ε²) r after dividing by v².
--
-- The projector is not constructed here: its diagonal identities and
-- trace are the premises of `retention`. The bound needs d ≠ 0 (see the
-- counterexample in `Arithmetic.RetainedDimensionExample`), but not
-- v ≠ 0: for v = 0 the conclusion 0 ≤ u² r is trivial.
module Arithmetic.RetainedDimension where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Nat.Base as ℕ using (ℕ; zero)
open import Data.Integer.Base
  using (ℤ; +_; +[1+_]; -[1+_]; 0ℤ; _+_; _*_; _≤_; NonNegative; Positive)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong)
open import Relation.Nullary.Negation using (contradiction)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R using (Matrix; _·_; _ᵀ; tr)
open import Matrix.Frobenius R using (energy)
open import Integer.Retention using (retention)

private
  square-nonNeg : ∀ x → NonNegative (x * x)
  square-nonNeg (+ zero) = _
  square-nonNeg +[1+ n ] = _
  square-nonNeg -[1+ n ] = _

  square-pos : ∀ d → d ≢ 0ℤ → Positive (d * d)
  square-pos (+ zero) d≢0 = contradiction refl d≢0
  square-pos +[1+ n ] _ = _
  square-pos -[1+ n ] _ = _

  swap-scales : ∀ d v a → d * d * (v * v * a) ≡ v * v * (d * (d * a))
  swap-scales = solve-∀

-- Clearing the denominator d: from d² a ≤ E and v² E ≤ u² d² b,
-- d² (v² a) ≤ d² (u² b), and d² > 0 cancels.
cleared-bound : ∀ d u v a b {E} → d ≢ 0ℤ →
  d * (d * a) ≤ E → v * v * E ≤ u * u * (d * (d * b)) →
  v * v * a ≤ u * u * b
cleared-bound d u v a b {E} d≢0 retained tolerance =
  Z.*-cancelˡ-≤-pos (v * v * a) (u * u * b) (d * d) {{square-pos d d≢0}} scaled
  where
  open Z.≤-Reasoning
  scaled : d * d * (v * v * a) ≤ d * d * (u * u * b)
  scaled = begin
    d * d * (v * v * a)     ≡⟨ swap-scales d v a ⟩
    v * v * (d * (d * a))   ≤⟨ Z.*-monoˡ-≤-nonNeg (v * v) {{square-nonNeg v}} retained ⟩
    v * v * E               ≤⟨ tolerance ⟩
    u * u * (d * (d * b))   ≡⟨ swap-scales d u b ⟨
    d * d * (u * u * b)     ∎

-- The dimension count: if s + k = r, d ≠ 0, d² k ≤ E and
-- v² E ≤ u² d² r, then v² r ≤ v² s + u² r.
retained-dimension : ∀ d u v s k r {E} → d ≢ 0ℤ → s ℕ.+ k ≡ r →
  d * (d * + k) ≤ E → v * v * E ≤ u * u * (d * (d * + r)) →
  v * v * + r ≤ v * v * + s + u * u * + r
retained-dimension d u v s k r d≢0 refl retained tolerance = begin
  v * v * + (s ℕ.+ k)           ≡⟨ cong (v * v *_) (Z.pos-+ s k) ⟩
  v * v * (+ s + + k)           ≡⟨ Z.*-distribˡ-+ (v * v) (+ s) (+ k) ⟩
  v * v * + s + v * v * + k     ≤⟨ Z.+-monoʳ-≤ (v * v * + s)
                                     (cleared-bound d u v (+ k) (+ (s ℕ.+ k)) d≢0 retained tolerance) ⟩
  v * v * + s + u * u * + (s ℕ.+ k) ∎
  where open Z.≤-Reasoning

-- The same count with d² k ≤ energy E supplied by `retention`:
-- E is the scaled residual and K the scaled kernel projector, given
-- through the diagonal identities (EKᵀ)ᵢᵢ = (KKᵀ)ᵢᵢ = d Kᵢᵢ and
-- tr K = d k.
retained-dimension-projector : ∀ {n} (E K : Matrix n n) d u v s k r →
  d ≢ 0ℤ → s ℕ.+ k ≡ r →
  (∀ i → (E · K ᵀ) i i ≡ d * K i i) →
  (∀ i → (K · K ᵀ) i i ≡ d * K i i) →
  tr K ≡ d * + k →
  v * v * energy E ≤ u * u * (d * (d * + r)) →
  v * v * + r ≤ v * v * + s + u * u * + r
retained-dimension-projector E K d u v s k r d≢0 s+k≡r h g t =
  retained-dimension d u v s k r d≢0 s+k≡r (retention E K d k h g t)
