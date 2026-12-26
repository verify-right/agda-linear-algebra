{-# OPTIONS --safe --without-K #-}
-- Determinants over a commutative ring: the product formula, multiplicativity,
-- congruence and scaling. The definition is in `Matrix.Determinant.Base`,
-- which this module re-exports.
--
-- The product laws are cases of two facts about functions of rows
-- (`Matrix.Determinant.Multilinear`):
--   * `product-expansion`: for A (d × k) and B (k × m),
--       D(AB) = Σ_{τ ∈ (Fin k)ᵈ} term(A, τ)·D(B_τ),
--     where B_τ has rows B_{τ₁}, …, B_{τ_d} (Cauchy–Binet before grouping
--     the words τ by their set of letters), because D is multilinear;
--   * `det-mul`: det(AB) = det(A)·det(B), because G(AB) = det(A)·G(B) for
--     every alternating multilinear G, and det is one.
-- Also `det-identity`, `det-cong`, and the scaling laws
--     det(xᵢNᵢⱼ) = (∏ xᵢ)·det N (`det-row-scale`) and
--     det(Nᵢⱼxⱼ) = det N·∏ xⱼ (`det-column-scale`, via det-mul). With
--     them, det of an integer matrix is divisible by ∏ xᵢ when its rows
--     (or columns) are divisible by the xᵢ.
-- No division, choice or decidable equality on R is used.
-- References: S. Lang, Algebra, Chapter XIII, §4, Proposition 4.10
--   (uniqueness of alternating forms) and Theorem 4.11 (det(AB));
--   Mathlib 35ec9f9683d3b0b7779e3c3cad1eee404e19498b,
--   Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean, `Matrix.det_mul`
--   (same expansion over all index maps); constructive counterpart.
-- Related: Cubical Agda (agda/cubical c37782bb4e382dc41035e0970409a0c17b55e6ce),
--   Cubical/Algebra/Determinant/Base.agda (Laplace expansion along any row
--   or column, `detTransp`; no multiplicativity).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Determinant {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate; allFin)
open import Data.Vec.Properties using (tabulate-allFin; tabulate-∘)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Matrix.Determinant.Sign R using (ε; ε-identity)
open import Matrix.Determinant.Base R public
open import Matrix.Determinant.Multilinear R using (term-multilinear; D-multilinear; expansion-times; alternating-times)
open import Matrix.Base semiring using (Matrix; _·_; I; _≋_; delta-right)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

private
  variable m k : ℕ

------------------------------------------------------------------------
-- Products

term-expansion : ∀ {d} (rs : Vec (Row k) d) (B : Fin k → Row m) (σ : Vec (Fin m) d) →
  term (rows-times rs B) σ ≈ box (λ τ → term rs τ * term (map B τ) σ)
term-expansion rs B σ = expansion-times (term-multilinear σ) rs B

-- D(AB) = Σ_τ term(A, τ)·D(B_τ), for A (d × k) and B (k × m).
product-expansion : ∀ {d} (rs : Vec (Row k) d) (B : Fin k → Row m) → D (rows-times rs B) ≈ box (λ τ → term rs τ * D (map B τ))
product-expansion rs B = expansion-times D-multilinear rs B

det-mul : ∀ {n} (A B : Matrix n n) → det (A · B) ≈ det A * det B
det-mul {n} A B = alternating-times (D-alternating n) D-multilinear A B

------------------------------------------------------------------------
-- Identity, congruence and scaling

det-identity : ∀ n → det (I {n}) ≈ 1#
det-identity n = trans (reflexive (P.cong (D {m = n}) (tabulate-allFin (I {n})))) (trans (weighted-units {m = n} ε (allFin n)) (ε-identity n))

private
  term-cong : ∀ {n} {M N : Fin n → Row m} → (∀ i j → M i j ≈ N i j) → ∀ σ → term (tabulate M) σ ≈ term (tabulate N) σ
  term-cong {n = zero} e [] = refl
  term-cong {n = suc n} e (a ∷ σ) = *-cong (e Fin.zero a) (term-cong (λ i → e (Fin.suc i)) σ)

det-cong : ∀ {n} {M N : Matrix n n} → M ≋ N → det M ≈ det N
det-cong {n} e = box-cong {d = n} (λ σ → *-congˡ (term-cong e σ))

-- ∏ᵢ xᵢ.
∏ : ∀ {n} → (Fin n → Carrier) → Carrier
∏ {zero} x = 1#
∏ {suc n} x = x Fin.zero * ∏ (λ i → x (Fin.suc i))

private
  term-scale : ∀ {n} (x : Fin n → Carrier) (N : Fin n → Row m) σ →
    term (tabulate (λ i j → x i * N i j)) σ ≈ ∏ x * term (tabulate N) σ
  term-scale {n = zero} x N [] = sym (*-identityˡ 1#)
  term-scale {n = suc n} x N (a ∷ σ) = trans (*-congˡ (term-scale (λ i → x (Fin.suc i)) (λ i → N (Fin.suc i)) σ))
    (solve 4 (λ p q r t → (p :* q) :* (r :* t) := (p :* r) :* (q :* t)) refl _ _ _ _)

-- Scaling row i by xᵢ multiplies det by ∏ xᵢ.
det-row-scale : ∀ {n} (x : Fin n → Carrier) (N : Matrix n n) → det (λ i j → x i * N i j) ≈ ∏ x * det N
det-row-scale {n} x N = trans (box-cong {d = n} (λ σ → trans (*-congˡ (term-scale x N σ))
    (solve 3 (λ e p t → e :* (p :* t) := p :* (e :* t)) refl (ε σ) (∏ x) (term (tabulate N) σ))))
  (box-scale {d = n} (∏ x) (λ σ → ε σ * term (tabulate N) σ))

-- Scaling column j by xⱼ multiplies det by ∏ xⱼ.
det-column-scale : ∀ {n} (x : Fin n → Carrier) (N : Matrix n n) → det (λ i j → N i j * x j) ≈ det N * ∏ x
det-column-scale {n} x N = begin
  det (λ i j → N i j * x j)
    ≈⟨ det-cong {n} (λ i j → sym (trans (sum-cong-≋ (λ l → solve 3 (λ a b c → a :* (b :* c) := (a :* b) :* c) refl (N i l) (x l) (I l j)))
                                         (delta-right j (λ l → N i l * x l)))) ⟩
  det (N · Dg)
    ≈⟨ det-mul N Dg ⟩
  det N * det Dg
    ≈⟨ *-congˡ (trans (det-row-scale x I) (trans (*-congˡ (det-identity n)) (*-identityʳ _))) ⟩
  det N * ∏ x ∎
  where
  Dg : Matrix n n
  Dg i j = x i * I i j
