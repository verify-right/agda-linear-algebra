{-# OPTIONS --safe --without-K #-}
-- Characteristic data for a finite extension: |F| = q is a power of a prime p
-- and p·1 = 0. Every finite field has this form (Lidl–Niederreiter,
-- Finite Fields, 2nd ed., Theorem 2.2 and Lemma 2.4). Here it is an explicit
-- hypothesis of the Artin–Schreier development, so the proof does not
-- depend on a vector-space dimension count over the prime field.
open import Data.Nat.Base using (ℕ; _^_)
open import Data.Nat.Primality using (Prime)
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Properties.Semiring.Mult using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
module LinearAlgebra.PrimeCharacteristic {q d Q : ℕ} (E : Extension q d Q) where

open Extension E using (field-K; oneK; zeroK)

K-ring : CommutativeRing _ _
K-ring = record { isCommutativeRing = field-K }

record Characteristic : Set where
  field
    p k : ℕ
    prime : Prime p
    card-F : q ≡ p ^ k
    char : _×_ (CommutativeRing.semiring K-ring) p oneK ≡ zeroK
