{-# OPTIONS --safe --without-K #-}
-- Mazur's inequality for powers, in valuations: sₖ(Aᵐ) ≥ m·sₖ(A).
--
-- `Arithmetic.SmithPower.prefix-pow` is the divisibility form: gₖ(A)^m ∣ gₖ(Aᵐ), where gₖ is the product of the k
-- smallest Smith factors. Fixing a prime p and writing sₖ(X) = v_p(gₖ(X)) = e₁ + … + e_k for the p-adic Smith
-- exponents of X, divisibility becomes the additive inequality
--     m · sₖ(A) ≤ sₖ(Aᵐ)                                                          (`exponent-pow`),
-- and the one-step product form gₖ(A)·gₖ(B) ∣ gₖ(AB) (`Arithmetic.SmithProduct.prefix-mul`) becomes
--     sₖ(A) + sₖ(B) ≤ sₖ(AB)                                                      (`exponent-mul`).
-- This is Mazur's inequality in the decreasing-slope convention for the p-primary part of a square integer matrix:
-- the Newton-type sums of the iterate dominate m times those of A. It does not identify the normalised Smith type of
-- an iterate with a Newton type; that identification needs a separate argument (atg_16 P1.1).
-- Reused: `Algebra.UniformizerValuation.valuation-dvd` and `valuation-mul` (agda-linear-algebra), the p-adic
-- valuation of ℤ from `Algebra.UniformizerValuationInteger`.
-- Reference: B. Mazur, Frobenius and the Hodge filtration, Bull. AMS 78 (1972); C. Cornut, "Mazur's Inequality and
-- Laffaille's Theorem", §1.
module Arithmetic.SmithPowerValuation where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_) renaming (_+_ to _+ₙ_; _*_ to _*ₙ_)
import Data.Nat.Properties as NP
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Integer.Smith using (Result)
open import Integer.SmithPrefix using (prefix)
open import Arithmetic.SmithProduct using (prefix-mul)
open import Arithmetic.SmithPower using (pow; gpow; prefix-pow)
open import Algebra.UniformizerValuation Z.+-*-commutativeRing
  using (Uniformizer; Dvd; valuation; valuation-dvd; valuation-mul; *-nz)

private
  -- Signed integer divisibility is the ring divisibility of the commutative ring ℤ.
  ∣⇒Dvd : ∀ {a b} → a ∣ b → Dvd a b
  ∣⇒Dvd {a} {b} (divides q eq) = q , P.trans eq (Z.*-comm q a)

module _ (U : Uniformizer) where

  -- The valuation of a power.
  gpow-val : ∀ g m (nz : ¬ (g P.≡ + 0)) (nzp : ¬ (gpow g m P.≡ + 0)) →
    valuation U (gpow g m) nzp P.≡ suc m *ₙ valuation U g nz
  gpow-val g zero nz nzp = P.trans (val-irr g nzp nz) (P.sym (NP.+-identityʳ _))
    where
    val-irr : ∀ x (p q : ¬ (x P.≡ + 0)) → valuation U x p P.≡ valuation U x q
    val-irr x p q = P.refl
  gpow-val g (suc m) nz nzp = P.trans
    (val-irr (g * gpow g m) nzp (*-nz U nz nzr))
    (P.trans (valuation-mul U g (gpow g m) nz nzr)
      (P.cong (valuation U g nz +ₙ_) (gpow-val g m nz nzr)))
    where
    nzr : ¬ (gpow g m P.≡ + 0)
    nzr e = nzp (P.trans (P.cong (g *_) e) (Z.*-zeroʳ g))
    val-irr : ∀ x (p q : ¬ (x P.≡ + 0)) → valuation U x p P.≡ valuation U x q
    val-irr x p q = P.refl

  -- One step: sₖ(A) + sₖ(B) ≤ sₖ(AB).
  exponent-mul : ∀ {m l n} {A : Matrix m n} {B : Matrix n l}
    (rA : Result A) (rB : Result B) (rAB : Result (A · B)) (k : ℕ) → k ≤ m → k ≤ l →
    (nzA : ¬ (+ prefix (Result.normal rA) k P.≡ + 0)) (nzB : ¬ (+ prefix (Result.normal rB) k P.≡ + 0))
    (nzAB : ¬ (+ prefix (Result.normal rAB) k P.≡ + 0)) →
    valuation U (+ prefix (Result.normal rA) k) nzA +ₙ valuation U (+ prefix (Result.normal rB) k) nzB
      ≤ valuation U (+ prefix (Result.normal rAB) k) nzAB
  exponent-mul rA rB rAB k km kl nzA nzB nzAB =
    NP.≤-trans (NP.≤-reflexive (P.sym (valuation-mul U _ _ nzA nzB)))
      (valuation-dvd U _ _ (*-nz U nzA nzB) nzAB (∣⇒Dvd (prefix-mul rA rB rAB k km kl)))

  -- Iterating: m · sₖ(A) ≤ sₖ(Aᵐ). Here `pow A m` is A^(m+1) and `gpow g m` is g^(m+1).
  exponent-pow : ∀ {n} {A : Matrix n n} (res : ∀ i → Result (pow A i)) (m k : ℕ) → k ≤ n →
    (nz : ¬ (+ prefix (Result.normal (res 0)) k P.≡ + 0))
    (nzm : ¬ (+ prefix (Result.normal (res m)) k P.≡ + 0)) →
    suc m *ₙ valuation U (+ prefix (Result.normal (res 0)) k) nz ≤ valuation U (+ prefix (Result.normal (res m)) k) nzm
  exponent-pow {A = A} res m k kn nz nzm =
    NP.≤-trans (NP.≤-reflexive (P.sym (gpow-val g m nz nzg)))
      (valuation-dvd U _ _ nzg nzm (∣⇒Dvd (prefix-pow res m k kn)))
    where
    g = + prefix (Result.normal (res 0)) k
    nzg : ¬ (gpow g m P.≡ + 0)
    nzg e = nzm (zero-divides (∣⇒Dvd (prefix-pow res m k kn)) e)
      where
      zero-divides : ∀ {a b} → Dvd a b → a P.≡ + 0 → b P.≡ + 0
      zero-divides (x , f) z = P.trans f (P.trans (P.cong (_* x) z) (Z.*-zeroˡ x))
