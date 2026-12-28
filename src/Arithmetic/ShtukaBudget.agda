{-# OPTIONS --safe --without-K #-}
-- The non-diagonal defect budget  δ(vu, S) ≤ δ(v, uS) + δ(u, S)  for integral matrices.
--
-- Saturation semantics. For an integral matrix A, `Arithmetic.Saturation.Split A r` writes A = J·F with J a basis
-- of the saturation Λ(col A) = col A ⊗ ℚ ∩ ℤᵐ (J has an integral left inverse) and F full (every vector has a
-- positive multiple in its image). The index of F is |Λ(col A) / col A|, and its local length at a prime p
-- (`Arithmetic.IndexCorrection.local-length`) is the p-part of that length.
-- Shtuka dictionary (notes on δ, §6): for S presented by a basis of Λ(S) = S ∩ ℤⁿ and an integral map u,
--   A = u · J_{Λ(S)} generates uΛ(S), s = Split A presents Λ(uS) ⊇ uΛ(S), so  source = δ_p(u, S);
--   u′ = Split (v · J_s) presents Λ(vuS) ⊇ vΛ(uS), so                        outer = δ_p(v, uS);
--   the composite split (`MatrixCorrection.Coordinates`) presents vuΛ(S) ⊆ Λ(vuS), so target = δ_p(vu, S).
-- `budget` drops the nonnegative kernel correction from `MatrixCorrection.Coordinates.Local.length-law`
-- (use `length-law` itself when the exact correction is needed).
-- Assumptions kept explicit (consumer obligations for an external shtuka): the lattice is the standard ℤⁿ
-- (or ℤ_(p)ⁿ after localization); u, v are integral matrices; S is given by an integral generator matrix;
-- lengths are p-local lengths of finite indices. Other lattices gℤⁿ need conjugation by g; arbitrary valuation
-- rings are not covered.
-- Provenance: first stated in the integration client ATG-linear-integration/RelativeIndex.agda (Codex,
-- agda-linear-algebra atg-migration 266f33b); it uses only ATG modules, so it lives here.
module Arithmetic.ShtukaBudget where

open import Data.Nat.Base using (ℕ; suc; _≤_; _+_)
import Data.Nat.Properties as N
open import Data.Nat.Primality using (Prime)
import Data.Integer.Properties as Z
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; subst)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Arithmetic.Saturation using (Split)
open import Arithmetic.MatrixIndex using (matrix-index)
import Arithmetic.MatrixCorrection as Correction
import Arithmetic.IndexCorrection

private
  drop : ∀ {a b c d} → a + b ≡ c + d → a ≤ c + d
  drop {a} {b} e = subst (a ≤_) e (N.m≤m+n a b)

module Budget {l m n r t} {A : Matrix m n} (v : Matrix l m)
    (s : Split A r) (u : Split (v · Split.J s) t)
    (q : ℕ) (prime : Prime (suc (suc q))) where
  open Arithmetic.IndexCorrection q prime using (local-length)
  private
    module C = Correction.Coordinates v s u
    module L = C.Local q prime

  source outer target : ℕ
  source = local-length (matrix-index (Split.F s) (Split.full s))
  outer = local-length (matrix-index (Split.F u) (Split.full u))
  target = local-length (matrix-index (Split.F C.composite) (Split.full C.composite))

  budget : target ≤ outer + source
  budget = drop {a = target} {b = local-length C.representatives} {c = outer} {d = source} L.length-law
