{-# OPTIONS --safe --without-K #-}
-- Smith normal form over K[X]/(Xⁿ) for a field K with decidable equality.
--
-- `Polynomial.TruncatedChain.total` makes K[X]/(Xⁿ) a chain ring. A series is zero modulo Xⁿ exactly when its
-- first n coefficients are zero, which is decidable (`zero?ₜ`). `Algebra.ChainSmith` then gives the Smith normal form
-- of every matrix over K[X]/(Xⁿ); `smith` below is that instance, and uniqueness of the pivots up to associates is
-- `Algebra.SmithDivisors.associate`. For n = 3, K = F₂ see `Algebra.TruncatedPolynomialSmithExample`, where the ring
-- is a table; this module is the general ring.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (∃)
open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec; yes; no)
module Algebra.TruncatedSeriesSmith {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (n : ℕ) where

open import Data.Fin.Base using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (all?; toℕ-fromℕ<; toℕ<n)
open import Data.List.Base using ([])
open import Relation.Nullary.Decidable using (map′)
import Relation.Binary.PropositionalEquality as PE
open import Function.Base using (_|>_)
import Polynomial.ListRing K as B
open import Polynomial.ListTruncated K using (_≈[_]_; agree; low; truncated)
import Polynomial.TruncatedChain K zero? inv as TC

R : CommutativeRing _ _
R = truncated n

zero?ₜ : ∀ p → Dec (p ≈[ n ] [])
zero?ₜ p = map′ to from (all? (λ i → zero? (B.coeff p (toℕ i))))
  where
  to : (∀ i → CommutativeRing._≈_ K (B.coeff p (toℕ i)) (CommutativeRing.0# K)) → p ≈[ n ] []
  to h = agree λ i lt → h (fromℕ< lt) |> λ e → PE.subst (λ j → CommutativeRing._≈_ K (B.coeff p j) (CommutativeRing.0# K)) (toℕ-fromℕ< lt) e
  from : p ≈[ n ] [] → ∀ i → CommutativeRing._≈_ K (B.coeff p (toℕ i)) (CommutativeRing.0# K)
  from h i = low h (toℕ i) (toℕ<n i)

-- `TC.total` is already the divisibility order of the ring `truncated n`.
totalₜ : ∀ p q → (∃ λ x → CommutativeRing._≈_ R q (CommutativeRing._*_ R p x)) ⊎ (∃ λ x → CommutativeRing._≈_ R p (CommutativeRing._*_ R q x))
totalₜ = TC.total n

open import Algebra.ChainSmith R zero?ₜ totalₜ public using (smith)
