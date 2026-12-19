{-# OPTIONS --safe --without-K #-}
-- The commutation (perfect shuffle) matrix and naturality of the Kronecker symmetry.
--
-- σ_{m,n} is the permutation matrix of the index swap Fin (m * n) → Fin (n * m), combine i j ↦ combine j i:
--     σ (combine i j) (combine j′ i′) = I i i′ * I j j′        (`σ-entry`).
-- Two laws:
--   * `σ-σ`:        σ_{m,n} · σ_{n,m} ≋ I, so σ is invertible and is its own inverse up to transposing the shape;
--   * `naturality`: σ_{p,m} · (A ⊗ B) ≋ (B ⊗ A) · σ_{q,n} for A : m × n and B : p × q.
-- The second is the symmetry of the Kronecker product as a monoidal structure: A ⊗ B and B ⊗ A differ only by
-- relabelling the index pairs, and the relabelling is natural in both arguments. It is the law index bookkeeping in
-- Künneth and block arguments appeals to informally.
--
-- Provenance: the commutation matrix K_{m,n} of Horn and Johnson, *Topics in Matrix Analysis*, §4.3, where the
-- statement is K_{p,m} (A ⊗ B) = (B ⊗ A) K_{q,n}; Mathlib has the same relabelling as `Matrix.kroneckerComm`
-- (Mathlib/LinearAlgebra/Matrix/Kronecker.lean). Here it is proved entrywise from `Matrix.Kronecker.entry`,
-- `sum-combine` and `delta-left`/`delta-right`, over any commutative semiring.
open import Algebra.Bundles using (CommutativeSemiring)
module Matrix.Commutation {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (_×_; _,_)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Kronecker R using (_⊗_; entry; by-pairs; sum-combine; sum-product; I-combine)
open import Matrix.Base semiring

private
  swap-middle : ∀ a b x y → (a * b) * (x * y) ≈ (a * x) * (b * y)
  swap-middle a b x y = trans (*-assoc a b (x * y))
    (trans (*-congˡ (trans (sym (*-assoc b x y)) (trans (*-congʳ (*-comm b x)) (*-assoc x b y))))
      (sym (*-assoc a x (b * y))))

-- The entries of the commutation matrix, as a function of index pairs.
swapEntry : ∀ {m n} → Fin m × Fin n → Fin n × Fin m → Carrier
swapEntry (i , j) (j′ , i′) = I i i′ * I j j′

σ : ∀ {m n} → Matrix (m ℕ.* n) (n ℕ.* m)
σ {m} {n} x y = swapEntry (remQuot {m} n x) (remQuot {n} m y)

σ-entry : ∀ {m n} (i : Fin m) (j : Fin n) j′ i′ →
  σ {m} {n} (combine i j) (combine j′ i′) ≡ I i i′ * I j j′
σ-entry {m} {n} i j j′ i′ =
  P.cong₂ swapEntry (remQuot-combine {k = n} i j) (remQuot-combine {k = m} j′ i′)

-- σ is a permutation matrix: composing the two shuffles is the identity.
σ-σ : ∀ {m n} → (σ {m} {n} · σ {n} {m}) ≋ I
σ-σ {m} {n} = by-pairs {m} {m} {n} {n} λ i i′ j j′ → begin
  sum (λ z → σ {m} {n} (combine i j) z * σ {n} {m} z (combine i′ j′))
    ≈⟨ sum-combine n _ ⟩
  sum {n} (λ b → sum {m} (λ a →
      σ {m} {n} (combine i j) (combine b a) * σ {n} {m} (combine b a) (combine i′ j′)))
    ≈⟨ sum-cong-≋ {n} (λ b → sum-cong-≋ {m} (λ a →
         reflexive (P.cong₂ _*_ (σ-entry i j b a) (σ-entry b a i′ j′)))) ⟩
  sum {n} (λ b → sum {m} (λ a → (I i a * I j b) * (I b j′ * I a i′)))
    ≈⟨ sum-cong-≋ {n} (λ b → sum-cong-≋ {m} (λ a → rearrange i i′ a j j′ b)) ⟩
  sum {n} (λ b → sum {m} (λ a → (I j b * I b j′) * (I i a * I a i′)))
    ≈⟨ sum-product {n} {m} (λ b → I j b * I b j′) (λ a → I i a * I a i′) ⟨
  sum {n} (λ b → I j b * I b j′) * sum {m} (λ a → I i a * I a i′)
    ≈⟨ *-cong (delta-right j′ (I j)) (delta-right i′ (I i)) ⟩
  I j j′ * I i i′
    ≈⟨ *-comm (I j j′) (I i i′) ⟩
  I i i′ * I j j′
    ≈⟨ I-combine i i′ j j′ ⟨
  I (combine i j) (combine i′ j′)  ∎
  where
  rearrange : ∀ {m n} (i i′ a : Fin m) (j j′ b : Fin n) →
    (I i a * I j b) * (I b j′ * I a i′) ≈ (I j b * I b j′) * (I i a * I a i′)
  rearrange i i′ a j j′ b = trans (*-congʳ (*-comm (I i a) (I j b)))
    (swap-middle (I j b) (I i a) (I b j′) (I a i′))

-- Naturality of the symmetry.
naturality : ∀ {m n p q} (A : Matrix m n) (B : Matrix p q) →
  (σ {p} {m} · (A ⊗ B)) ≋ ((B ⊗ A) · σ {q} {n})
naturality {m} {n} {p} {q} A B = by-pairs {p} {n} {m} {q} λ k j i l → begin
  sum (λ z → σ {p} {m} (combine k i) z * (A ⊗ B) z (combine j l))
    ≈⟨ sum-combine m _ ⟩
  sum {m} (λ a → sum {p} (λ b →
      σ {p} {m} (combine k i) (combine a b) * (A ⊗ B) (combine a b) (combine j l)))
    ≈⟨ sum-cong-≋ {m} (λ a → sum-cong-≋ {p} (λ b →
         reflexive (P.cong₂ _*_ (σ-entry k i a b) (entry A B a j b l)))) ⟩
  sum {m} (λ a → sum {p} (λ b → (I k b * I i a) * (A a j * B b l)))
    ≈⟨ sum-cong-≋ {m} (λ a → sum-cong-≋ {p} (λ b →
         trans (*-congʳ (*-comm (I k b) (I i a))) (swap-middle (I i a) (I k b) (A a j) (B b l)))) ⟩
  sum {m} (λ a → sum {p} (λ b → (I i a * A a j) * (I k b * B b l)))
    ≈⟨ sum-product {m} {p} (λ a → I i a * A a j) (λ b → I k b * B b l) ⟨
  sum {m} (λ a → I i a * A a j) * sum {p} (λ b → I k b * B b l)
    ≈⟨ *-cong (delta-left i (λ a → A a j)) (delta-left k (λ b → B b l)) ⟩
  A i j * B k l
    ≈⟨ *-comm (A i j) (B k l) ⟩
  B k l * A i j
    ≈⟨ *-cong (delta-right l (B k)) (delta-right j (A i)) ⟨
  sum {q} (λ d → B k d * I d l) * sum {n} (λ e → A i e * I e j)
    ≈⟨ sum-product {q} {n} (λ d → B k d * I d l) (λ e → A i e * I e j) ⟩
  sum {q} (λ d → sum {n} (λ e → (B k d * I d l) * (A i e * I e j)))
    ≈⟨ sum-cong-≋ {q} (λ d → sum-cong-≋ {n} (λ e → swap-middle (B k d) (A i e) (I d l) (I e j))) ⟨
  sum {q} (λ d → sum {n} (λ e → (B k d * A i e) * (I d l * I e j)))
    ≈⟨ sum-cong-≋ {q} (λ d → sum-cong-≋ {n} (λ e →
         reflexive (P.cong₂ _*_ (entry B A k d i e) (σ-entry d e j l)))) ⟨
  sum {q} (λ d → sum {n} (λ e →
      (B ⊗ A) (combine k i) (combine d e) * σ {q} {n} (combine d e) (combine j l)))
    ≈⟨ sum-combine q _ ⟨
  sum (λ w → (B ⊗ A) (combine k i) w * σ {q} {n} w (combine j l))  ∎
