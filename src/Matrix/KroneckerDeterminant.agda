{-# OPTIONS --safe --without-K #-}
-- The determinant of a Kronecker product.
--
--     det (A ⊗ B) = det A ^ n · det B ^ m        for A : m × m and B : n × n            (`det-⊗`)
-- Proof, following the classical one. Split the product,
--     A ⊗ B = (A ⊗ Iₙ) · (Iₘ ⊗ B)      (`Matrix.Kronecker.mixed-product`),
-- and compute the two factors.
--   * Iₘ ⊗ B is block diagonal with m copies of B: `kron-I-split` identifies I_{1+m} ⊗ B with
--     bd B (Iₘ ⊗ B), so `Matrix.DeterminantBlockDiagonal.det-bd` and induction give
--     det (Iₘ ⊗ B) = det B ^ m        (`det-I⊗`).
--   * A ⊗ Iₙ is Iₙ ⊗ A read through the index exchange combine i k ↦ combine k i (`shuffle`), which is the
--     perfect-shuffle permutation; by `Matrix.DeterminantReindex.det-reindex` and `det-cast` the determinants agree
--     (`det-⊗I`), so det (A ⊗ Iₙ) = det A ^ n.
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
open import Data.Fin.Base as Fin using (Fin; cast; combine; remQuot; toℕ)
open import Data.Fin.Properties as FP using (toℕ-injective; toℕ-cast; remQuot-combine; combine-remQuot)
open import Data.Product.Base using (proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; ≋-sym; ≋-trans; ·-identityˡ; ·-identityʳ)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring R) using (_⊗_; entry; by-pairs; mixed-product; ⊗-cong)
open import Matrix.BlockDiagonal R using (bd)
open import Matrix.Determinant R using (det; det-cong; det-mul; det-identity)
open import Matrix.DeterminantReindex R using (det-reindex; det-cast)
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
-- The perfect shuffle: A ⊗ I is I ⊗ A reindexed

-- combine i k ↦ combine k i.
shuffle : ∀ m n → Fin (m ℕ.* n) → Fin (n ℕ.* m)
shuffle m n x = combine (proj₂ (remQuot {m} n x)) (proj₁ (remQuot {m} n x))

shuffle-combine : ∀ m n (i : Fin m) (k : Fin n) → shuffle m n (combine i k) P.≡ combine k i
shuffle-combine m n i k = P.cong (λ r → combine (proj₂ r) (proj₁ r)) (remQuot-combine {m} {n} i k)

shuffle-inv : ∀ m n (x : Fin (m ℕ.* n)) → shuffle n m (shuffle m n x) P.≡ x
shuffle-inv m n x = P.trans (P.cong (λ z → shuffle n m (shuffle m n z)) (P.sym back))
  (P.trans (P.cong (shuffle n m) (shuffle-combine m n i k)) (P.trans (shuffle-combine n m k i) back))
  where
  i = proj₁ (remQuot {m} n x)
  k = proj₂ (remQuot {m} n x)
  back : combine i k P.≡ x
  back = combine-remQuot {m} n x

shuffle-injective : ∀ m n {x y : Fin (m ℕ.* n)} → shuffle m n x P.≡ shuffle m n y → x P.≡ y
shuffle-injective m n {x} {y} e =
  P.trans (P.sym (shuffle-inv m n x)) (P.trans (P.cong (shuffle n m) e) (shuffle-inv m n y))

module _ {m n} (A : Matrix m m) where
  private
    eq : m ℕ.* n P.≡ n ℕ.* m
    eq = NP.*-comm m n

    σ : Fin (m ℕ.* n) → Fin (m ℕ.* n)
    σ x = cast (P.sym eq) (shuffle m n x)

    σ-inj : ∀ {x y} → σ x P.≡ σ y → x P.≡ y
    σ-inj {x} {y} e′ = shuffle-injective m n (toℕ-injective
      (P.trans (P.sym (toℕ-cast (P.sym eq) (shuffle m n x)))
        (P.trans (P.cong toℕ e′) (toℕ-cast (P.sym eq) (shuffle m n y)))))

    cast-back : ∀ (z : Fin (n ℕ.* m)) → cast eq (cast (P.sym eq) z) P.≡ z
    cast-back z = toℕ-injective (P.trans (toℕ-cast eq (cast (P.sym eq) z)) (toℕ-cast (P.sym eq) z))

    N : Matrix (m ℕ.* n) (m ℕ.* n)
    N i j = (I {n} ⊗ A) (cast eq i) (cast eq j)

    through : (A ⊗ I {n}) ≋ (λ i j → N (σ i) (σ j))
    through = by-pairs {m} {m} {n} {n} go
      where
      go : ∀ i j k l → (A ⊗ I {n}) (combine i k) (combine j l) ≈ N (σ (combine i k)) (σ (combine j l))
      go i j k l = begin
        (A ⊗ I {n}) (combine i k) (combine j l)   ≈⟨ reflexive (entry A I i j k l) ⟩
        A i j * I k l                             ≈⟨ *-comm _ _ ⟩
        I k l * A i j                             ≈⟨ reflexive (P.sym (entry I A k l i j)) ⟩
        (I {n} ⊗ A) (combine k i) (combine l j)   ≈⟨ reflexive (P.sym (P.cong₂ (I {n} ⊗ A) (step i k) (step j l))) ⟩
        N (σ (combine i k)) (σ (combine j l))     ∎
        where
        step : ∀ (a : Fin m) (b : Fin n) → cast eq (σ (combine a b)) P.≡ combine b a
        step a b = P.trans (cast-back (shuffle m n (combine a b))) (shuffle-combine m n a b)

  -- det (A ⊗ I) = det (I ⊗ A).
  det-⊗I : det (A ⊗ I {n}) ≈ det (I {n} ⊗ A)
  det-⊗I = trans (det-cong through) (trans (det-reindex σ σ-inj N) (det-cast eq (I {n} ⊗ A)))

------------------------------------------------------------------------
-- The determinant of a Kronecker product

det-⊗ : ∀ {m n} (A : Matrix m m) (B : Matrix n n) → det (A ⊗ B) ≈ det A ^ n * det B ^ m
det-⊗ {m} {n} A B = begin
  det (A ⊗ B)                             ≈⟨ det-cong split ⟩
  det ((A ⊗ I {n}) · (I {m} ⊗ B))         ≈⟨ det-mul (A ⊗ I {n}) (I {m} ⊗ B) ⟩
  det (A ⊗ I {n}) * det (I {m} ⊗ B)       ≈⟨ *-cong (trans (det-⊗I A) (det-I⊗ n A)) (det-I⊗ m B) ⟩
  det A ^ n * det B ^ m                   ∎
  where
  split : (A ⊗ B) ≋ ((A ⊗ I {n}) · (I {m} ⊗ B))
  split = ≋-sym (≋-trans (mixed-product A (I {n}) (I {m}) B) (⊗-cong (·-identityʳ A) (·-identityˡ B)))
