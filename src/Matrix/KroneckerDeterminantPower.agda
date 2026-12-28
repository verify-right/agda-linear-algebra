{-# OPTIONS --safe --without-K #-}
-- The determinant of an iterated Kronecker power.
--
-- For A an m×m matrix and `power k A = A ⊗ A ⊗ ⋯ ⊗ A` (k factors, `Matrix.Kronecker.power`),
--
--     det (power k A) = det A ^ (k * m ^ (k ∸ 1))        (`det-power`)
--
-- by induction on k from `Matrix.KroneckerDeterminant.det-⊗` (agda-linear-algebra):
--
--     det (A ⊗ B) = det A ^ n * det B ^ m        for A : m × m and B : n × n            (`det-⊗`)
--
-- The induction step applies `det-⊗` to `power (suc k) A = A ⊗ power k A`, with B = power k A of
-- size m ^ k, giving det (power (suc k) A) = det A ^ (m ^ k) * det (power k A) ^ m; substituting
-- the inductive hypothesis and folding the exponent arithmetic (`exponent-suc`) yields the closed
-- form. `k ∸ 1` (truncated subtraction) keeps the statement total: at k = 0 the exponent is
-- 0 * m ^ 0 = 0, matching det (power 0 A) = det (I {1}) = 1# = det A ^ 0.
--
-- Reference: R. Horn and C. Johnson, Topics in Matrix Analysis, Cambridge University Press, 1991,
--   Lemma 4.2.10 (the case k = 1 of `det-⊗`, iterated); Mathlib `Matrix.det_kronecker`
--   (Mathlib/LinearAlgebra/Matrix/Kronecker.lean) proves the k = 1 identity this result iterates.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.KroneckerDeterminantPower {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _∸_)
import Data.Nat.Properties as NP
import Data.Fin.Base as Fin
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-congˡ; ^-homo-*; ^-assocʳ)

open import Matrix.Base semiring using (Matrix)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring R) using (_⊗_; power; I)
open import Matrix.Determinant R using (det; det-cong; det-identity)
open import Matrix.KroneckerDeterminant R using (det-⊗)

------------------------------------------------------------------------
-- Exponent arithmetic

-- The exponent in `det-power`.
exponent : ℕ → ℕ → ℕ
exponent m k = k ℕ.* m ℕ.^ (k ∸ 1)

-- The recurrence that each step of the induction produces:
--   m ^ k + exponent m k * m ≡ exponent m (suc k).
exponent-suc : ∀ m k → m ℕ.^ k ℕ.+ exponent m k ℕ.* m ≡ exponent m (suc k)
exponent-suc m zero = P.refl
exponent-suc m (suc k) = begin
  m ℕ.^ suc k ℕ.+ (suc k ℕ.* m ℕ.^ k) ℕ.* m    ≡⟨ P.cong (m ℕ.^ suc k ℕ.+_) (NP.*-assoc (suc k) (m ℕ.^ k) m) ⟩
  m ℕ.^ suc k ℕ.+ suc k ℕ.* (m ℕ.^ k ℕ.* m)    ≡⟨ P.cong (λ z → m ℕ.^ suc k ℕ.+ suc k ℕ.* z) (NP.*-comm (m ℕ.^ k) m) ⟩
  m ℕ.^ suc k ℕ.+ suc k ℕ.* (m ℕ.* m ℕ.^ k)    ≡⟨⟩
  suc (suc k) ℕ.* m ℕ.^ suc k                  ∎
  where open P.≡-Reasoning

------------------------------------------------------------------------
-- Determinant of an iterated Kronecker power

-- det (power 0 A) ≈ 1#: `power 0 A` is the constant 1×1 matrix, equal to I {1}.
det-power-zero : ∀ {m} (A : Matrix m m) → det (power 0 A) ≈ 1#
det-power-zero {m} A = trans (det-cong {M = power 0 A} {N = I {1}} (λ { Fin.zero Fin.zero → refl })) (det-identity 1)

open import Relation.Binary.Reasoning.Setoid setoid

det-power : ∀ {m} k (A : Matrix m m) → det (power k A) ≈ det A ^ exponent m k
det-power {m} zero A = det-power-zero A
det-power {m} (suc k) A = begin
  det (A ⊗ power k A)                              ≈⟨ det-⊗ A (power k A) ⟩
  det A ^ (m ℕ.^ k) * det (power k A) ^ m          ≈⟨ *-congˡ (^-congˡ m (det-power k A)) ⟩
  det A ^ (m ℕ.^ k) * (det A ^ exponent m k) ^ m   ≈⟨ *-congˡ (^-assocʳ (det A) (exponent m k) m) ⟩
  det A ^ (m ℕ.^ k) * det A ^ (exponent m k ℕ.* m) ≈⟨ sym (^-homo-* (det A) (m ℕ.^ k) (exponent m k ℕ.* m)) ⟩
  det A ^ (m ℕ.^ k ℕ.+ exponent m k ℕ.* m)         ≈⟨ reflexive (P.cong (det A ^_) (exponent-suc m k)) ⟩
  det A ^ exponent m (suc k)                       ∎
