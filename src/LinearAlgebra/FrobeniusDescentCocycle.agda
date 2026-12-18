{-# OPTIONS --safe --without-K #-}
-- Finite cyclic semilinear descent: the fixed-vector half, for a general cocycle.
--
-- K = 𝔽_q, σ(x) = x^q with σ^d = id (d = suc f). A : Matrix n n is a cocycle,
-- F_A(x) = A·σ(x) its semilinear map, with F_A^d = id (`cocycle-period`; the
-- Row-level specialization of `Semilinear.Cocycle.from-cocycle` for the
-- concrete field 𝔽_q, proved directly here to stay in the dot/Row vocabulary
-- already used by `LinearAlgebra.ArtinSchreier` and `LinearAlgebra.
-- FrobeniusDescentExact` — bridging to the generic `Matrix.Base` representation
-- was not attempted, see docs/FrobeniusCocycleDescent.md).
--
-- For the trace-dual pair (basis, dual) of `LinearAlgebra.FrobeniusDescentExact`
-- (size d, from `LinearAlgebra.OrbitBasis.Periodic.ExactOrder`) and a vector
-- v : Row n, put
--   T_j(v) = tr_d(dual j ⊙ v),   tr_d the twisted trace of F_A (`LinearAlgebra.TwistedTrace`).
-- Then T_j(v) is F_A-fixed (`descended-fixed`), by the generic telescoping
-- argument `trace-fixed`, applied with no further hypothesis on A beyond the
-- cocycle condition — this half of descent needs no Hilbert 90.
--
-- What is NOT proved here: that every vector is recovered as a combination
-- Σ_j basisⱼ · T_j(v) of these fixed vectors. That reconstruction needs A to
-- be a coboundary A = B⁻¹·σ(B) (multiplicative Hilbert 90, matrix form;
-- Serre, Local Fields, Ch. X §1; Lang, Algebra, Ch. VI §10, Thm. 10.1) — see
-- reducing the open theorem to the existence of B (the computation is given
-- at the end of this file). Constructing B needs a matrix-valued generalization of the rank argument in
-- `LinearAlgebra.OrbitBasis` (independence of characters, Artin's theorem),
-- not attempted; see ATG-DESCENT-HANDOFF.md (agda-tensor-geometry) and
-- docs/FrobeniusCocycleDescent.md for the construction sketch.
open import Data.Nat.Base using (ℕ)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FrobeniusDescentCocycle {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (σ : Fin q → Fin q) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b)
  (f : ℕ) (n : ℕ) where

open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; cong; sym; trans)
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; Matrix; dot; dot-cong; _≐_; dot-scale)
open CommutativeRing Field using (_+_; _*_; 0#; +-abelianGroup) renaming (Carrier to K)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-+ʳ; dot-zeroʳ)
import LinearAlgebra.TwistedTrace as TT
open import Algebra.Construct.Pointwise (Fin n) using () renaming (abelianGroup to liftRow)

------------------------------------------------------------------------
-- Vectors, the cocycle matrix A and its semilinear map F_A.

σRow : Row n → Row n
σRow x i = σ (x i)

module _ (A : Matrix n n) where

  applyA : Row n → Row n
  applyA x k = dot (A k) (σRow x)

  -- F_A is additive and kills 0.
  applyA-cong : ∀ {x y} → x ≐ y → applyA x ≐ applyA y
  applyA-cong e k = dot-cong (A k) (λ i → cong σ (e i))

  applyA-+ : ∀ x y → applyA (λ i → x i + y i) ≐ (λ k → applyA x k + applyA y k)
  applyA-+ x y k = trans (dot-cong (A k) (λ i → add (x i) (y i))) (dot-+ʳ (A k) (σRow x) (σRow y))

  applyA-0 : applyA (λ _ → 0#) ≐ (λ _ → 0#)
  applyA-0 k = dot-zeroʳ (A k) (σRow (λ _ → 0#)) (λ i → trans (cong σ refl) σ0)

  -- Scalar pulled out: F_A(c ⊙ v) = σ(c) ⊙ F_A(v), the semilinearity law.
  dot-scaleʳ : ∀ {m} (c : K) (u x : Row m) → dot u (λ i → c * x i) ≡ c * dot u x
  dot-scaleʳ c u x = trans (dot-sym u _)
    (trans (dot-scale c x u) (cong (c *_) (dot-sym x u)))

  applyA-scale : ∀ c v → applyA (λ i → c * v i) ≐ (λ k → σ c * applyA v k)
  applyA-scale c v k = trans (dot-cong (A k) (λ i → mul c (v i)))
    (dot-scaleʳ (σ c) (A k) (σRow v))

  ------------------------------------------------------------------------
  -- The twisted trace of F_A, as an instance of the generic abelian-group trace.

  private
    G : AbelianGroup _ _
    G = liftRow +-abelianGroup
    module T = TT G

  -- F_A iterated t times, reusing the generic abelian-group power so that
  -- `descended-fixed` below is a direct application of `trace-fixed`.
  iterateF : ℕ → Row n → Row n
  iterateF = T.pow applyA applyA-cong applyA-+ applyA-0

  iterateF-cong : ∀ t {x y} → x ≐ y → iterateF t x ≐ iterateF t y
  iterateF-cong zero e = e
  iterateF-cong (suc t) e = applyA-cong (iterateF-cong t e)

  -- σ-iteration of a scalar.
  σpow : ℕ → K → K
  σpow zero c = c
  σpow (suc t) c = σ (σpow t c)

  -- Semilinearity transported along iteration: F_A^t(c ⊙ v) = σ^t(c) ⊙ F_A^t(v).
  iterateF-scale : ∀ t c v → iterateF t (λ i → c * v i) ≐ (λ k → σpow t c * iterateF t v k)
  iterateF-scale zero c v k = refl
  iterateF-scale (suc t) c v k = trans (applyA-cong (iterateF-scale t c v) k) (applyA-scale (σpow t c) (iterateF t v) k)

  trow : ℕ → Row n → Row n
  trow = T.tr applyA applyA-cong applyA-+ applyA-0

  -- Given F_A^d = id (the explicit cocycle condition for F_A), the twisted
  -- trace of any vector is F_A-fixed — the fixed-vector half of descent,
  -- with no further hypothesis on A.
  descended-fixed : ∀ d (period : ∀ x → iterateF d x ≐ x) w → applyA (trow d w) ≐ trow d w
  descended-fixed d period w = T.trace-fixed applyA applyA-cong applyA-+ applyA-0 d w (period w)

-- Reconstruction — recovering v from the fixed vectors T_j(v) — is NOT
-- proved in this module. Section "Reconstruction needs Hilbert 90" of
-- docs/FrobeniusCocycleDescent.md derives the obstruction precisely: writing
-- N_t = iterate A t (the twisted norm, `Semilinear.Matrix.pow` in the general
-- Matrix.Base vocabulary), one computes
--   Σ_j basisⱼ · T_j(v) = Σ_{t<d} αₜ ⊙ F_A^t(v),   αₜ = Σⱼ basisⱼ·σᵗ(dualⱼ),
-- using only the semilinearity law `iterateF-scale` above (no further
-- hypothesis on A); the scalars αₜ satisfy Σₜ αₜ·σᵗ(x) = x for every scalar
-- x (that identity is exactly `certificate` in LinearAlgebra.
-- FrobeniusDescentExact). This forces Σⱼ basisⱼ·T_j(v) = v whenever A = I
-- (the known case, `FrobeniusDescentExact.reconstruct-vector`), but not for
-- a general cocycle A: the operator v ↦ Σₜ αₜ ⊙ F_A^t(v) equals the identity
-- on Row n iff A is a coboundary A = B⁻¹·σ(B) for some invertible B (then
-- F_A^t(v) = B⁻¹·σᵗ(B·v) and the sum collapses to B⁻¹·(Σₜαₜ·σᵗ(Bv)) = B⁻¹·Bv = v
-- by the scalar identity, entrywise on Bv). That existence statement is
-- multiplicative Hilbert 90 in matrix form (Serre, Local Fields, Ch. X §1;
-- Lang, Algebra, Ch. VI §10, Thm. 10.1); its construction needs a
-- matrix-valued generalization of the independence-of-characters rank
-- argument in LinearAlgebra.OrbitBasis, not attempted here. See
-- ATG-DESCENT-HANDOFF.md (agda-tensor-geometry) for the full proof plan.
