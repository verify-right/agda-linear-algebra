{-# OPTIONS --safe --without-K #-}
-- Traces in a finite free commutative algebra (`Algebra.FiniteFree`): Tr(x·a) = x·Tr a and Tr(r·1) = n·r.
-- Additivity is `Algebra.FiniteFree.trace-+`; change of basis is `Algebra.FreeAlgebraNormBasis`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter VI, §5.
-- Constructive counterpart of Mathlib `Algebra.trace_algebraMap` (Mathlib/RingTheory/Trace/Defs.lean).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.FreeAlgebraTrace {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (sum; sum-cong-≋; *-distribˡ-sum)
open import Matrix.CauchyBinet R using (I-diag)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum-replicate)
open import Algebra.Properties.Monoid.Mult +-monoid using (_×_)
open import Algebra.FiniteFree R

module _ {n : ℕ} (T : Table n) where
  open Table T

  trace-scale : (x : Carrier) (a : El n) → trace T (λ i → x * a i) ≈ x * trace T a
  trace-scale x a = trans (sum-cong-≋ {n} (λ k → M-scale T x a k k)) (sym (*-distribˡ-sum {n} x (λ k → M T a k k)))

  -- r·1, the image of r in the algebra.
  scalar : Carrier → El n
  scalar r i = r * one i

  trace-one : trace T one ≈ n × 1#
  trace-one = trans (sum-cong-≋ {n} (λ k → trans (M-one T k k) (I-diag k))) (sum-replicate n)

  trace-scalar : (r : Carrier) → trace T (scalar r) ≈ n × r
  trace-scalar r = begin
    trace T (scalar r)          ≈⟨ sum-cong-≋ {n} (λ k → trans (M-scale T r one k k) (trans (*-congˡ (trans (M-one T k k) (I-diag k))) (*-identityʳ r))) ⟩
    sum {n} (λ _ → r)           ≈⟨ sum-replicate n ⟩
    n × r                       ∎
