{-# OPTIONS --safe --without-K #-}
-- The determinant of a Kronecker product.
--
--     det (A ⊗ B) = det A ^ n · det B ^ m        for A : m × m and B : n × n            (`det-⊗`)
-- Proof, following the classical one. Split the product,
--     A ⊗ B = (A ⊗ Iₙ) · (Iₘ ⊗ B)      (`Matrix.KroneckerMonoidal.split`),
-- and compute the two factors.
--   * Iₘ ⊗ B is block diagonal with m copies of B: `kron-I-split` identifies I_{1+m} ⊗ B with
--     bd B (Iₘ ⊗ B), so `Matrix.DeterminantBlockDiagonal.det-bd` and induction give
--     det (Iₘ ⊗ B) = det B ^ m        (`det-I⊗`).
--   * A ⊗ B is B ⊗ A read through the perfect shuffle (`Matrix.KroneckerMonoidal.swap`), and an injective renaming
--     of indices keeps the determinant (`Matrix.DeterminantReindex.det-rename`), so det (A ⊗ B) = det (B ⊗ A)
--     (`det-swap`) and det (A ⊗ Iₙ) = det A ^ n.
-- No sign is computed anywhere: the shuffle enters only through a permutation matrix and its transpose, whose
-- determinants cancel.
-- Requested by agda-tensor-geometry (ATG-REQUESTS.md, atg_16 P1.6: degrees of tensor products of Breuil–Kisin-type
-- matrices).
-- Reference: R. Horn and C. Johnson, Topics in Matrix Analysis, Cambridge University Press, 1991, Lemma 4.2.10;
--   Mathlib `Matrix.det_kronecker` (Mathlib/LinearAlgebra/Matrix/Kronecker.lean) proves the same identity.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.KroneckerDeterminant {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; combine)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring R) using (_⊗_; entry; by-pairs)
open import Matrix.KroneckerMonoidal (CommutativeRing.commutativeSemiring R) using (split; swap)
open import Matrix.KroneckerMonoidal (CommutativeRing.commutativeSemiring R) public
  using (shuffle; shuffle-combine; shuffle-inv; shuffle-injective)
open import Matrix.BlockDiagonal R using (bd)
open import Matrix.Determinant R using (det; det-cong; det-mul; det-identity)
open import Matrix.DeterminantReindex R using (det-rename)
open import Matrix.DeterminantBlockDiagonal R using (det-bd; bd-ll; bd-lr; bd-rl; bd-rr)

------------------------------------------------------------------------
-- The identity block: I ⊗ B is block diagonal

kron-I-split : ∀ {m n} (B : Matrix n n) → (I {suc m} ⊗ B) ≋ bd B (I {m} ⊗ B)
kron-I-split {m} {n} B = by-pairs {suc m} {suc m} {n} {n} go
  where
  go : ∀ i j k l → (I {suc m} ⊗ B) (combine i k) (combine j l) ≈ bd B (I {m} ⊗ B) (combine i k) (combine j l)
  go Fin.zero Fin.zero k l = trans (trans (reflexive (entry I B Fin.zero Fin.zero k l)) (*-identityˡ _))
    (reflexive (P.sym (bd-ll B (I {m} ⊗ B) k l)))
  go Fin.zero (Fin.suc j) k l = trans (trans (reflexive (entry I B Fin.zero (Fin.suc j) k l)) (zeroˡ _))
    (reflexive (P.sym (bd-lr B (I {m} ⊗ B) k (combine j l))))
  go (Fin.suc i) Fin.zero k l = trans (trans (reflexive (entry I B (Fin.suc i) Fin.zero k l)) (zeroˡ _))
    (reflexive (P.sym (bd-rl B (I {m} ⊗ B) (combine i k) l)))
  go (Fin.suc i) (Fin.suc j) k l = trans (reflexive (entry I B (Fin.suc i) (Fin.suc j) k l))
    (trans (sym (reflexive (entry I B i j k l))) (reflexive (P.sym (bd-rr B (I {m} ⊗ B) (combine i k) (combine j l)))))

-- det (I ⊗ B) = det B ^ m.
det-I⊗ : ∀ m {n} (B : Matrix n n) → det (I {m} ⊗ B) ≈ det B ^ m
det-I⊗ zero {n} B = trans (det-cong {M = I {0} ⊗ B} {N = I {0}} (λ ())) (det-identity 0)
det-I⊗ (suc m) {n} B = begin
  det (I {suc m} ⊗ B)             ≈⟨ det-cong (kron-I-split B) ⟩
  det (bd B (I {m} ⊗ B))          ≈⟨ det-bd B (I {m} ⊗ B) ⟩
  det B * det (I {m} ⊗ B)         ≈⟨ *-congˡ (det-I⊗ m B) ⟩
  det B * det B ^ m               ∎

------------------------------------------------------------------------
-- Exchanging the factors

-- det (A ⊗ B) = det (B ⊗ A).
det-swap : ∀ {m n} (A : Matrix m m) (B : Matrix n n) → det (A ⊗ B) ≈ det (B ⊗ A)
det-swap {m} {n} A B = trans (det-cong (swap A B)) (det-rename (NP.*-comm m n) (shuffle m n) (shuffle-injective m n) (B ⊗ A))

-- det (A ⊗ I) = det (I ⊗ A).
det-⊗I : ∀ {m n} (A : Matrix m m) → det (A ⊗ I {n}) ≈ det (I {n} ⊗ A)
det-⊗I A = det-swap A I

------------------------------------------------------------------------
-- The determinant of a Kronecker product

det-⊗ : ∀ {m n} (A : Matrix m m) (B : Matrix n n) → det (A ⊗ B) ≈ det A ^ n * det B ^ m
det-⊗ {m} {n} A B = begin
  det (A ⊗ B)                             ≈⟨ det-cong (split A B) ⟩
  det ((A ⊗ I {n}) · (I {m} ⊗ B))         ≈⟨ det-mul (A ⊗ I {n}) (I {m} ⊗ B) ⟩
  det (A ⊗ I {n}) * det (I {m} ⊗ B)       ≈⟨ *-cong (trans (det-⊗I A) (det-I⊗ n A)) (det-I⊗ m B) ⟩
  det A ^ n * det B ^ m                   ∎
