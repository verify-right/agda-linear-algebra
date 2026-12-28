{-# OPTIONS --safe --without-K #-}
-- Size against divisibility for a determinant, integer form.
--
-- Let A be a d × d integer matrix with det A ≠ 0. Suppose the squared norm of every row is at most B, and
-- p_i^{e_i} divides det A for distinct primes p_1, …, p_k. Then
--
--   (∏ p_i^{e_i})² ≤ B^d.                                              (`size-against-divisibility`)
--
-- Proof. The prime powers are coprime, so their product divides det A and is at most ∣det A∣
-- (`Arithmetic.PrimeBudgetBound.chebyshev`). Hadamard's inequality gives (det A)² ≤ ∏ ‖rᵢ‖² ≤ B^d
-- (`Matrix.IntegerHadamard.hadamard-ℤ`, `Arithmetic.RankLiouville.norms-rows`).
--
-- In logarithms: Σ e_i log p_i ≤ ½ d log B. Over ℤ this is the finite core of the inequality
-- "covolume + index ≥ −height" for a lattice with a twist at each prime, where the height of the
-- family of Gram determinants is carried by the divisibility exponents e_i. The statement over algebraic
-- integers, with one p-adic embedding per prime, is not formalized.
-- Source: grh-lean `New.TwistedLattice.covolume_add_index_nonneg` and `covolumeLe_of_normSqAt_le`
-- (New/Reduction/Lattices/TwistedLattice.lean); related: Bost (2001), Laurent (1994).
module Arithmetic.SizeVersusDivisibility where

open import Data.Nat.Base as ℕ using (ℕ; _^_; _*_)
open import Data.Integer.Base as ℤ using (ℤ; +_; ∣_∣; +≤+) renaming (_≤_ to _≤ᶻ_; _*_ to _*ᶻ_)
import Data.Integer.Properties as Z
import Data.Nat.Properties as NP
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Data.Nat.Divisibility using (_∣_)
open import Arithmetic.IntegerRational using (ordered; square-nonneg)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; Row)
import Matrix.Hadamard Z.+-*-commutativeRing ordered square-nonneg as HZ
open import Data.Vec.Base using (tabulate)
open import Arithmetic.PrimeBudget using (base; Primes; budget)
open import Arithmetic.PrimeBudgetBound using (chebyshev)
open import Arithmetic.RankLiouville using (norms-rows)
open import Matrix.IntegerHadamard using (hadamard-ℤ)

private
  sq-abs : ∀ x → x *ᶻ x ≡ + ∣ x ∣ *ᶻ + ∣ x ∣
  sq-abs (+ n) = refl
  sq-abs ℤ.-[1+ n ] = refl

size-against-divisibility : ∀ {d} (A : Matrix d d) B qs e → det A ≢ + 0 → Primes qs → Unique qs →
  All (λ q → base q ^ e q ∣ ∣ det A ∣) qs → (∀ i → HZ.dot (A i) (A i) ≤ᶻ + B) →
  + (budget e qs * budget e qs) ≤ᶻ + (B ^ d)
size-against-divisibility {d} A B qs e nz ps us hs rows =
  Z.≤-trans (+≤+ (NP.*-mono-≤ le le))
  (Z.≤-trans (Z.≤-reflexive (Z.pos-* ∣ det A ∣ ∣ det A ∣))
  (Z.≤-trans (Z.≤-reflexive (P.sym (sq-abs (det A))))
  (Z.≤-trans (hadamard-ℤ A) (norms-rows A B rows))))
  where le = chebyshev e nz ps us hs
