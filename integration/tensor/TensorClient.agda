{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
module TensorClient {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
import Polynomial.ListRing R as P
open import Data.Nat.Base as N using (ℕ; zero; suc; _^_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.Combinatorics using (_C_)
open import Data.List.Base using ([]; _∷_; length; map)
open import Data.List.Properties using (length-map)
import Relation.Binary.PropositionalEquality as E
open import Tensor.Finite commutativeSemiring using (Tensor)
open import Tensor.Decomposition commutativeSemiring using (Exact)
open import Tensor.Legwise using (module Ops)
open Ops commutativeSemiring using (power)
open import Arithmetic.LevelCount using (count; count-binomial)
private
  S = CommutativeRing.commutativeSemiring P.polyRing

open import Tensor.Coefficients commutativeSemiring S using (Laws)

private
  first : ∀ p q → P.coeff (p P.*ₚ q) 0 ≈ P.coeff p 0 * P.coeff q 0
  first [] q = sym (zeroˡ _)
  first (a ∷ p) q = trans (P.coeff-*-cons a p q 0) (+-identityʳ _)

  step : ∀ p q i → P.coeff (p P.*ₚ q) (suc i) ≈
    P.coeff p 0 * P.coeff q (suc i) + P.coeff (P.tl p P.*ₚ q) i
  step [] q i = sym (trans (+-identityʳ _) (zeroˡ _))
  step (a ∷ p) q i = P.coeff-*-cons a p q (suc i)

laws : Laws
laws = record
  { coeff = P.coeff ; tail = P.tl ; X = P.X ; C = P.const
  ; respect = P.at ; nil = λ _ → refl ; plus = P.coeff-+
  ; constant = λ a q i → trans (P.at (P.*-comm (P.const a) q) i)
      (trans (P.at (P.*-const q a) i) (P.coeff-· a q i))
  ; next = P.coeff-tl ; start = first ; step = step
  ; shift₀ = λ q → P.at (P.X-shift q) 0
  ; shift = λ q i → P.at (P.X-shift q) (suc i)
  ; unit = refl }

open import Tensor.Degeneration commutativeSemiring S laws public
open import Tensor.Extraction commutativeSemiring S laws using (slots; extract)
open import Tensor.Amplification commutativeSemiring S laws public

slots-count : ∀ m h → slots m h E.≡ count m h
slots-count zero h = E.refl
slots-count (suc m) zero = E.refl
slots-count (suc m) (suc h) = E.cong₂ N._+_ (slots-count m (suc h)) (slots-count (suc m) h)

binomial : ∀ m h → slots m h E.≡ (h N.+ m) C m
binomial m h = E.trans (slots-count m h) (E.trans (count-binomial m h)
  (E.cong (_C m) (NP.+-comm m h)))

exact : ∀ {d ds h r} {T : Tensor (d ∷ ds)} → Approx T h r →
  Exact T (r N.* ((h N.+ length ds) C length ds))
exact {ds = ds} {h} {r} {T} f =
  E.subst (λ n → Exact T (r N.* n)) (binomial (length ds) h) (extract f)

powers : ∀ {d ds h r} {T : Tensor (d ∷ ds)} → Approx T h r → ∀ k →
  Exact (power T k) ((r ^ k) N.* (((k N.* h) N.+ length ds) C length ds))
powers {ds = ds} {h} {r} {T} f k =
  E.subst (λ m → Exact (power T k) ((r ^ k) N.* (((k N.* h) N.+ m) C m)))
    (length-map (_^ k) ds) (exact (amplify f k))

bound : ∀ r k h m → (r ^ k) N.* (((k N.* h) N.+ m) C m) ≤ (r ^ k) N.* (suc (k N.* h) ^ m)
bound r k h m = NP.*-monoʳ-≤ (r ^ k)
  (E.subst (_≤ suc (k N.* h) ^ m) (binomial m (k N.* h)) (overhead m (k N.* h)))

open import Tensor.Overhead using (good-power)
open import Data.Product.Base using (∃; _,_) renaming (_×_ to _∧_)

-- Request overhead at most 2^b with b/N ≤ 1/q for positive q.
efficient-power : ∀ {d ds h r} {T : Tensor (d ∷ ds)} → Approx T h r →
  ∀ q → ∃ λ k → ∃ λ b → ∃ λ size →
  1 ≤ k ∧ q N.* b ≤ k ∧ size ≤ (r ^ k) N.* (2 ^ b) ∧ Exact (power T k) size
efficient-power {ds = ds} {h} {r} f q =
  let k , b , pos , rate , cost = good-power (length ds) h q
  in k , b , ((r ^ k) N.* (((k N.* h) N.+ length ds) C length ds)) , pos , rate ,
    NP.≤-trans (bound r k h (length ds)) (NP.*-monoʳ-≤ (r ^ k) cost) , powers f k

import Tensor.Formula commutativeSemiring as F
module Circuit {d ds h r} {T : Tensor (d ∷ ds)} (a : Approx T h r) where
  open F.Compile (exact a) public
