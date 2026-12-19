{-# OPTIONS --safe --without-K #-}
-- The determinant of a block-diagonal matrix is the product of the blocks' determinants.
--
--     det (bd P Q) = det P · det Q                                                   (`det-bd`)
-- for P : k × k, Q : m × m and `bd` from `Matrix.BlockDiagonal`. The proof splits the matrix,
--     bd P Q = bd P I · bd I Q      (`Matrix.BlockDiagonal.bd-bd`),
-- so by multiplicativity it is enough to treat the two one-sided cases.
--   * `det-bd-left`: det (bd I Q) = det Q, by induction on the size of the identity block. The first column of
--     bd I Q is the unit vector e₀, so `Matrix.Determinant.Block.det-block` strips one row and column, and the
--     minor is again of this shape.
--   * `det-bd-right`: det (bd P I) = det P, from the previous case and `det-bd-swap`.
-- `det-bd-swap`: det (bd P Q) = det (bd Q P), although the two sides have the propositionally equal but distinct
-- index types Fin (k + m) and Fin (m + k). The block exchange is an index permutation, so
-- `Matrix.DeterminantReindex.det-reindex` and `det-cast` give the equality with no sign bookkeeping; the exchange is
-- injective because exchanging twice is the identity (`swapIx-inv`).
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.8.5 (determinants of block matrices);
--   S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII, §4.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.DeterminantBlockDiagonal {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; cast; splitAt; _↑ˡ_; _↑ʳ_; toℕ)
open import Data.Fin.Properties as FP using (toℕ-injective; toℕ-cast; splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using (inj₁; inj₂; [_,_])
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; ≋-refl; ≋-trans; ≋-sym; ·-identityˡ; ·-identityʳ)
open import Matrix.BlockCat semiring using (vcat; hcat; fin-cases; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ)
open import Matrix.BlockDiagonal R using (bd; bd-bd; bd-cong)
open import Matrix.Determinant R using (det; det-cong; det-mul; det-identity)
open import Matrix.Determinant.Block R using (det-block)
open import Matrix.DeterminantReindex R using (det-reindex; det-cast)

private
  Z : ∀ {a b} → Matrix a b
  Z _ _ = 0#

  -- Entries of bd, by block.
  bd-ll : ∀ {k m} (P : Matrix k k) (Q : Matrix m m) a b → bd P Q (a ↑ˡ m) (b ↑ˡ m) P.≡ P a b
  bd-ll {k} {m} P Q a b = P.trans (vcat-↑ˡ (hcat P (Z {k} {m})) (hcat (Z {m} {k}) Q) a (b ↑ˡ m)) (hcat-↑ˡ P (Z {k} {m}) a b)

  bd-lr : ∀ {k m} (P : Matrix k k) (Q : Matrix m m) a y → bd P Q (a ↑ˡ m) (k ↑ʳ y) P.≡ 0#
  bd-lr {k} {m} P Q a y = P.trans (vcat-↑ˡ (hcat P (Z {k} {m})) (hcat (Z {m} {k}) Q) a (k ↑ʳ y)) (hcat-↑ʳ P (Z {k} {m}) a y)

  bd-rl : ∀ {k m} (P : Matrix k k) (Q : Matrix m m) x b → bd P Q (k ↑ʳ x) (b ↑ˡ m) P.≡ 0#
  bd-rl {k} {m} P Q x b = P.trans (vcat-↑ʳ (hcat P (Z {k} {m})) (hcat (Z {m} {k}) Q) x (b ↑ˡ m)) (hcat-↑ˡ (Z {m} {k}) Q x b)

  bd-rr : ∀ {k m} (P : Matrix k k) (Q : Matrix m m) x y → bd P Q (k ↑ʳ x) (k ↑ʳ y) P.≡ Q x y
  bd-rr {k} {m} P Q x y = P.trans (vcat-↑ʳ (hcat P (Z {k} {m})) (hcat (Z {m} {k}) Q) x (k ↑ʳ y)) (hcat-↑ʳ (Z {m} {k}) Q x y)

------------------------------------------------------------------------
-- Exchanging the two blocks

-- The index exchange Fin (k + m) → Fin (m + k).
swapIx : ∀ k m → Fin (k ℕ.+ m) → Fin (m ℕ.+ k)
swapIx k m = [ (λ a → m ↑ʳ a) , (λ y → y ↑ˡ k) ] ∘ splitAt k
  where open import Function.Base using (_∘_)

swapIx-↑ˡ : ∀ k m (a : Fin k) → swapIx k m (a ↑ˡ m) P.≡ m ↑ʳ a
swapIx-↑ˡ k m a rewrite splitAt-↑ˡ k a m = P.refl

swapIx-↑ʳ : ∀ k m (y : Fin m) → swapIx k m (k ↑ʳ y) P.≡ y ↑ˡ k
swapIx-↑ʳ k m y rewrite splitAt-↑ʳ k m y = P.refl

-- Exchanging twice is the identity, so the exchange is injective.
swapIx-inv : ∀ k m (x : Fin (k ℕ.+ m)) → swapIx m k (swapIx k m x) P.≡ x
swapIx-inv k m = fin-cases k m _
  (λ a → P.trans (P.cong (swapIx m k) (swapIx-↑ˡ k m a)) (swapIx-↑ʳ m k a))
  (λ y → P.trans (P.cong (swapIx m k) (swapIx-↑ʳ k m y)) (swapIx-↑ˡ m k y))

swapIx-injective : ∀ k m {x y : Fin (k ℕ.+ m)} → swapIx k m x P.≡ swapIx k m y → x P.≡ y
swapIx-injective k m {x} {y} e =
  P.trans (P.sym (swapIx-inv k m x)) (P.trans (P.cong (swapIx m k) e) (swapIx-inv k m y))

module _ {k m} (P : Matrix k k) (Q : Matrix m m) where
  private
    eq : k ℕ.+ m P.≡ m ℕ.+ k
    eq = NP.+-comm k m

    σ : Fin (k ℕ.+ m) → Fin (k ℕ.+ m)
    σ x = cast (P.sym eq) (swapIx k m x)

    σ-inj : ∀ {x y} → σ x P.≡ σ y → x P.≡ y
    σ-inj {x} {y} e′ = swapIx-injective k m (toℕ-injective
      (P.trans (P.sym (toℕ-cast (P.sym eq) (swapIx k m x)))
        (P.trans (P.cong toℕ e′) (toℕ-cast (P.sym eq) (swapIx k m y)))))

    -- casting back and forth is the identity
    cast-back : ∀ (z : Fin (m ℕ.+ k)) → cast eq (cast (P.sym eq) z) P.≡ z
    cast-back z = toℕ-injective (P.trans (toℕ-cast eq (cast (P.sym eq) z)) (toℕ-cast (P.sym eq) z))

    -- bd P Q is bd Q P read through the exchange.
    through : ∀ x y → bd P Q x y ≈ bd Q P (swapIx k m x) (swapIx k m y)
    through = fin-cases k m _
      (λ a → fin-cases k m _
        (λ b → reflexive (P.trans (bd-ll P Q a b) (P.sym (P.trans (P.cong₂ (bd Q P) (swapIx-↑ˡ k m a) (swapIx-↑ˡ k m b)) (bd-rr Q P a b)))))
        (λ y′ → reflexive (P.trans (bd-lr P Q a y′) (P.sym (P.trans (P.cong₂ (bd Q P) (swapIx-↑ˡ k m a) (swapIx-↑ʳ k m y′)) (bd-rl Q P a y′))))))
      (λ x′ → fin-cases k m _
        (λ b → reflexive (P.trans (bd-rl P Q x′ b) (P.sym (P.trans (P.cong₂ (bd Q P) (swapIx-↑ʳ k m x′) (swapIx-↑ˡ k m b)) (bd-lr Q P x′ b)))))
        (λ y′ → reflexive (P.trans (bd-rr P Q x′ y′) (P.sym (P.trans (P.cong₂ (bd Q P) (swapIx-↑ʳ k m x′) (swapIx-↑ʳ k m y′)) (bd-ll Q P x′ y′))))))

    N : Matrix (k ℕ.+ m) (k ℕ.+ m)
    N i j = bd Q P (cast eq i) (cast eq j)

  det-bd-swap : det (bd P Q) ≈ det (bd Q P)
  det-bd-swap = trans (det-cong through′) (trans (det-reindex σ σ-inj N) (det-cast eq (bd Q P)))
    where
    through′ : bd P Q ≋ (λ i j → N (σ i) (σ j))
    through′ x y = trans (through x y)
      (reflexive (P.cong₂ (bd Q P) (P.sym (cast-back (swapIx k m x))) (P.sym (cast-back (swapIx k m y)))))

------------------------------------------------------------------------
-- One block at a time, then the product

-- det (bd I Q) = det Q, by induction on the size of the identity block.
det-bd-left : ∀ k {m} (Q : Matrix m m) → det (bd (I {k}) Q) ≈ det Q
det-bd-left zero {m} Q = det-cong {M = bd (I {0}) Q} {N = Q} (λ i j → refl)
det-bd-left (suc k) {m} Q = begin
  det M                                         ≈⟨ det-block M below ⟩
  M Fin.zero Fin.zero * det minor               ≈⟨ *-identityˡ _ ⟩
  det minor                                     ≈⟨ det-cong minor-is-bd ⟩
  det (bd (I {k}) Q)                            ≈⟨ det-bd-left k Q ⟩
  det Q                                         ∎
  where
  M : Matrix (suc (k ℕ.+ m)) (suc (k ℕ.+ m))
  M = bd (I {suc k}) Q

  minor : Matrix (k ℕ.+ m) (k ℕ.+ m)
  minor i j = M (Fin.suc i) (Fin.suc j)

  below : ∀ i → M (Fin.suc i) Fin.zero ≈ 0#
  below = fin-cases k m _
    (λ a → reflexive (bd-ll (I {suc k}) Q (Fin.suc a) Fin.zero))
    (λ y → reflexive (bd-rl (I {suc k}) Q y Fin.zero))

  minor-is-bd : minor ≋ bd (I {k}) Q
  minor-is-bd = fin-cases k m _
    (λ a → fin-cases k m _
      (λ b → reflexive (P.trans (bd-ll (I {suc k}) Q (Fin.suc a) (Fin.suc b)) (P.sym (bd-ll (I {k}) Q a b))))
      (λ y → reflexive (P.trans (bd-lr (I {suc k}) Q (Fin.suc a) y) (P.sym (bd-lr (I {k}) Q a y)))))
    (λ x → fin-cases k m _
      (λ b → reflexive (P.trans (bd-rl (I {suc k}) Q x (Fin.suc b)) (P.sym (bd-rl (I {k}) Q x b))))
      (λ y → reflexive (P.trans (bd-rr (I {suc k}) Q x y) (P.sym (bd-rr (I {k}) Q x y)))))

-- det (bd P I) = det P.
det-bd-right : ∀ {k} (P : Matrix k k) m → det (bd P (I {m})) ≈ det P
det-bd-right P m = trans (det-bd-swap P (I {m})) (det-bd-left m P)

-- The determinant of a block-diagonal matrix.
det-bd : ∀ {k m} (P : Matrix k k) (Q : Matrix m m) → det (bd P Q) ≈ det P * det Q
det-bd {k} {m} P Q = begin
  det (bd P Q)                         ≈⟨ det-cong split ⟩
  det (bd P (I {m}) · bd (I {k}) Q)    ≈⟨ det-mul (bd P (I {m})) (bd (I {k}) Q) ⟩
  det (bd P (I {m})) * det (bd (I {k}) Q)
    ≈⟨ *-cong (det-bd-right P m) (det-bd-left k Q) ⟩
  det P * det Q                        ∎
  where
  split : bd P Q ≋ (bd P (I {m}) · bd (I {k}) Q)
  split = ≋-sym (≋-trans (bd-bd P (I {k}) (I {m}) Q) (bd-cong (·-identityʳ P) (·-identityˡ Q)))
