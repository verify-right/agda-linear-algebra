{-# OPTIONS --safe --without-K #-}
-- Finite power form of the two-site comparison in Eto, Proposition 5.5.
-- https://hexagonmath.org/pdf/2612.04265v1#page=22
-- Compress X once to a square matrix of determinant d. Its kth power
-- is a compression of X^⊗k, so the same certificate serves every prime.
module Arithmetic.SmithPowerBudget where

open import Data.Nat.Base using (ℕ; _*_; _^_; _∸_)
import Data.Nat.Properties as N
open import Data.Nat.Divisibility using (_∣_)
open import Data.Integer.Base using (+_; _-_)
import Data.Integer.Properties as Z
import Data.Integer.Divisibility.Signed as D
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans; sym; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
private
  R = Z.+-*-commutativeRing
  S = CommutativeRing.commutativeSemiring R
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix; _·_; ·-cong; ≋-refl; ≋-trans)
open import Matrix.Determinant R using (det; det-cong)
open import Matrix.Kronecker S using (power; power-mul)
open import Matrix.KroneckerDeterminantPower R using (det-power; exponent)
import Matrix.DivisibilityBudget R as Ring
open import Integer.Smith using (Result)
open import Arithmetic.SmithMinor using (module Certificate; compression-divisor)
open import Arithmetic.MinorCongruence using (minor-divisor)
open import Arithmetic.MinorPrimePower using (Approximant; approximant; pos-^)
open import Arithmetic.PrimeBudget using (Primes; base; budget; combine-listed)

private
  compress-power : ∀ {m n r d} k (X : Matrix m n) (L : Matrix r m) (V : Matrix n r) →
    det (L · X · V) ≡ + d →
    det (power k L · power k X · power k V) ≡ + (d ^ exponent r k)
  compress-power {r = r} {d} k X L V e = trans
    (sym (det-cong (≋-trans (power-mul k (L · X) V)
      (·-cong {B = power k V} (power-mul k L X) ≋-refl))))
    (trans (det-power k (L · X · V))
      (trans (cong (λ a → a Ring.^ exponent r k) e) (pos-^ d (exponent r k))))

module _ {m n} {X : Matrix m n} (s : Result X) where
  open Certificate s using (r; d)

  power-local : ∀ k (sk : Result (power k X)) q e ρ → Approximant sk q e ρ →
    base q ^ (e * (r ^ k ∸ ρ)) ∣ d ^ exponent r k
  power-local k sk q e ρ (approximant B ranked close) with Certificate.compression s
  ... | L , V , eq = subst (_∣ d ^ exponent r k) (N.^-*-assoc (base q) e loss)
    (D.∣⇒∣ᵤ (subst (D._∣ + (d ^ exponent r k)) (pos-^ a loss)
      (subst (((+ a) Ring.^ loss) D.∣_) (compress-power k X L V eq)
        (compression-divisor (power k X) _ (minor-divisor (power k X) B (+ a) ranked close)
          (power k L) (power k V)))))
    where
    a = base q ^ e
    loss = r ^ k ∸ ρ

  power-budget : ∀ k (sk : Result (power k X)) {qs} (e ρ : ℕ → ℕ) → Primes qs → Unique qs →
    All (λ q → Approximant sk q (e q) (ρ q)) qs →
    budget (λ q → e q * (r ^ k ∸ ρ q)) qs ∣ d ^ exponent r k
  power-budget k sk e ρ ps us hs = combine-listed _ ps us (local hs)
    where
    local : ∀ {qs} → All (λ q → Approximant sk q (e q) (ρ q)) qs →
      All (λ q → base q ^ (e q * (r ^ k ∸ ρ q)) ∣ d ^ exponent r k) qs
    local [] = []
    local (h ∷ rest) = power-local k sk _ _ _ h ∷ local rest
