{-# OPTIONS --safe --without-K #-}
-- Prime-power form of Eto, The Integers We Thought We Knew, Proposition 5.1(a).
-- https://hexagonmath.org/pdf/2612.04265v1#page=19
--
-- Let X have rational rank r and Smith index D, the product of its nonzero
-- invariant factors. If X ≡ B (mod p^e) entrywise and B has rational rank ρ,
-- then p^(e(r ∸ ρ)) ∣ D in ℕ, so e(r ∸ ρ) ≤ v_p(D). The congruences at
-- distinct primes may use different matrices B; their prime-power
-- certificates multiply to a single divisor of D.
module Arithmetic.MinorPrimePower where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_; _∸_; _≤_)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility using (_∣_)
open import Data.List.Base using (List; _∷_)
open import Data.Fin.Base using (Fin)
open import Data.List.Relation.Unary.All using (All; []) renaming (_∷_ to _∷ᵃ_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Integer.Base as ℤ using (ℤ; +_; _-_)
import Data.Integer.Properties as Z
import Data.Integer.Divisibility.Signed as Signed
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
import Matrix.DivisibilityBudget Z.+-*-commutativeRing as Ring
open import Integer.Smith using (Result)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank)
open import Arithmetic.SmithMinor using (module Certificate)
open import Arithmetic.SmithPrimeBudget using (module For)
open import Arithmetic.MatrixIndex using (smith-order)
open import Arithmetic.MinorCongruence using (index-divisor)
open import Arithmetic.PrimeBudget using (base; budget; Primes; combine-listed)
open import Group.ExactIndex using (positive)
import NumberTheory.Valuation

-- The embedding ℕ → ℤ preserves powers.
pos-^ : ∀ a k → (+ a) Ring.^ k ≡ + (a ^ k)
pos-^ a zero = refl
pos-^ a (suc k) = trans (cong (+ a ℤ.*_) (pos-^ a k)) (sym (Z.pos-* a (a ^ k)))

module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r; d)

  -- Proposition 5.1(a) with a natural modulus, read in ℕ.
  modulus-divisor : ∀ {ρ} (B : Matrix m n) a → Rank (λ i j → ι (B i j)) ρ →
    (∀ i j → + a Signed.∣ X i j - B i j) → a ^ (r ∸ ρ) ∣ d
  modulus-divisor {ρ} B a ranked close =
    Signed.∣⇒∣ᵤ (subst (Signed._∣ + d) (pos-^ a (r ∸ ρ)) (index-divisor {r = ρ} s B (+ a) ranked close))

  -- A modulus a^e contributes the exponent e(r ∸ ρ); a need not be prime.
  power-divisor : ∀ {ρ} (B : Matrix m n) a e → Rank (λ i j → ι (B i j)) ρ →
    (∀ i j → + (a ^ e) Signed.∣ X i j - B i j) → a ^ (e * (r ∸ ρ)) ∣ d
  power-divisor {ρ} B a e ranked close =
    subst (_∣ d) (N.^-*-assoc a e (r ∸ ρ)) (modulus-divisor B (a ^ e) ranked close)

  -- The same certificate as a lower bound on the valuation v_p(D),
  -- p = base q, the valuation used by `Arithmetic.SmithPrimeBudget`.
  valuation-bound : ∀ q {ρ} (B : Matrix m n) e → Rank (λ i j → ι (B i j)) ρ →
    (∀ i j → + (base q ^ e) Signed.∣ X i j - B i j) → e * (r ∸ ρ) ≤ For.weight s q
  valuation-bound q B e ranked close = Equivalence.to
    (NumberTheory.Valuation.divides⇔ q (NumberTheory.Valuation.factorize q d {{positive (smith-order s)}}) _)
    (power-divisor B (base q) e ranked close)

  -- A rank-ρ approximation of X modulo (base q)^e.
  record Approximant (q e ρ : ℕ) : Set where
    constructor approximant
    field
      matrix : Matrix m n
      rank : Rank (λ i j → ι (matrix i j)) ρ
      close : ∀ i j → + (base q ^ e) Signed.∣ X i j - matrix i j

  -- Approximants at distinct primes p_q = base q give ∏_q p_q^(e_q (r ∸ ρ_q)) ∣ D.
  approximant-budget : ∀ {qs} (e ρ : ℕ → ℕ) → Primes qs → Unique qs →
    All (λ q → Approximant q (e q) (ρ q)) qs → budget (λ q → e q * (r ∸ ρ q)) qs ∣ d
  approximant-budget e ρ ps us as = combine-listed _ ps us (local as)
    where
    local : ∀ {qs} → All (λ q → Approximant q (e q) (ρ q)) qs →
      All (λ q → base q ^ (e q * (r ∸ ρ q)) ∣ d) qs
    local [] = []
    local {q ∷ _} (approximant B ranked close ∷ᵃ as) =
      power-divisor B (base q) (e q) ranked close ∷ᵃ local as
