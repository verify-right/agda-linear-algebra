{-# OPTIONS --safe --without-K #-}
-- Norms in a finite free commutative algebra (`Algebra.FiniteFree`): N(r·1) = rⁿ.
-- Multiplicativity is `Algebra.FiniteFree.norm-mul`; change of basis is `Algebra.FreeAlgebraNormBasis`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter VI, §5.
-- Constructive counterpart of Mathlib `Algebra.norm_algebraMap` (Mathlib/RingTheory/Norm/Basic.lean).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.FreeAlgebraNorm {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; I; _≋_)
open import Matrix.Determinant R using (det; det-cong; det-identity; det-row-scale; ∏)
open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.FiniteFree R
open import Algebra.FreeAlgebraTrace R using (scalar) public

private
  ∏-const : ∀ n r → ∏ {n} (λ _ → r) ≈ r ^ n
  ∏-const zero r = refl
  ∏-const (suc n) r = *-congˡ (∏-const n r)

det-scalar : ∀ {n} (r : Carrier) → det {n} (λ i j → r * I {n} i j) ≈ r ^ n
det-scalar {n} r = begin
  det {n} (λ i j → r * I {n} i j)        ≈⟨ det-row-scale (λ _ → r) (I {n}) ⟩
  ∏ {n} (λ _ → r) * det (I {n})      ≈⟨ *-cong (∏-const n r) (det-identity n) ⟩
  r ^ n * 1#                         ≈⟨ *-identityʳ _ ⟩
  r ^ n                              ∎

module _ {n : ℕ} (T : Table n) where
  open Table T

  M-scalar : (r : Carrier) → M T (scalar T r) ≋ (λ i j → r * I {n} i j)
  M-scalar r k j = trans (M-scale T r one k j) (*-congˡ (M-one T k j))

  norm-scalar : (r : Carrier) → norm T (scalar T r) ≈ r ^ n
  norm-scalar r = trans (det-cong {M = M T (scalar T r)} {N = λ i j → r * I {n} i j} (M-scalar r)) (det-scalar {n} r)

  norm-cong : {a b : El n} → (∀ i → a i ≈ b i) → norm T a ≈ norm T b
  norm-cong {a} {b} e = det-cong {M = M T a} {N = M T b} (M-cong T e)
