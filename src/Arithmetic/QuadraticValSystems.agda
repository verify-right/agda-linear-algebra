{-# OPTIONS --safe --without-K #-}
-- `ValSystem`s of `Arithmetic.HeightLeIdeal` for the ramified and the inert primes of ℤ[√d].
--
-- Ramified (d = u·p, p ∤ u): one ideal 𝔭 of degree 1, v_𝔭 = v_p(N a) (`Arithmetic.QuadraticRamifiedPrime`).
-- Inert (d a nonresidue mod p): one ideal of degree 2 with v_𝔭 = k, where v_p(N a) = k + k
--   (`Arithmetic.QuadraticInertPrime.Inert.inert-valuation`).
-- Additivity: v_p(N(ab)) = v_p(N a) + v_p(N b) (`Arithmetic.QuadraticIntegerNorm.w-mul`); for the inert prime, halve it.
-- The split primes are not covered: additivity of v⁺ is not proved (`Arithmetic.QuadraticSplitPrime` defines v⁺ by a
-- precision depending on a).
module Arithmetic.QuadraticValSystems where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _*_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_) renaming (_*_ to _*ᶻ_; _-_ to _-ᶻ_)
open import Data.Integer.Divisibility.Signed using (_∣_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl)
open import Relation.Nullary using (¬_)
open import Data.Nat.Primality using (Prime)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; _⊗_; Regular; regular-mul; w; w-mul)
import Arithmetic.QuadraticInertPrime as I
open import Arithmetic.HeightLeIdeal using (ValSystem; ∑)
open ValSystem

ramified-system : ∀ {d} q → Prime (base q) → ValSystem d q
ramified-system {d} q pp = record
  { n = 1 ; f = λ _ → 1 ; v = λ a r _ → w q a r ; v-irr = λ _ _ _ _ → refl
  ; v-mul = λ a b ra rb _ → w-mul q pp a b ra rb
  ; sum = λ a ra → P.trans (NP.+-identityʳ _) (NP.*-identityˡ _) }

private
  half-unique : ∀ m s → m + m ≡ s + s → m ≡ s
  half-unique m s e = NP.*-cancelˡ-≡ m s 2 (P.trans (P.cong (λ z → m + z) (NP.+-identityʳ m))
    (P.trans e (P.sym (P.cong (λ z → s + z) (NP.+-identityʳ s)))))

-- Any prime at which v_p(N a) is always even: one ideal of degree 2, v_𝔭 = v_p(N a)/2.
halved-system : ∀ {d q} (pp : Prime (base q)) → (∀ a (r : Regular {d} a) → Σ ℕ (λ k → w q a r ≡ k + k)) → ValSystem d q
halved-system {d} {q} pp ev = record
  { n = 1 ; f = λ _ → 2 ; v = λ a r _ → k a r
  ; v-irr = λ a r r′ _ → half-unique (k a r) (k a r′) (P.trans (P.sym (e a r)) (e a r′))
  ; v-mul = λ a b ra rb _ → half-unique (k (a ⊗ b) (regular-mul a b ra rb)) (k a ra + k b rb)
      (P.trans (P.sym (e (a ⊗ b) (regular-mul a b ra rb)))
        (P.trans (w-mul q pp a b ra rb)
          (P.trans (P.cong₂ _+_ (e a ra) (e b rb)) (swap (k a ra) (k a ra) (k b rb) (k b rb)))))
  ; sum = λ a ra → P.trans (NP.+-identityʳ _) (P.trans (P.cong (λ z → k a ra + z) (NP.+-identityʳ (k a ra))) (P.sym (e a ra))) }
  where
  k : ∀ a → Regular a → ℕ
  k a r = proj₁ (ev a r)
  e : ∀ a (r : Regular a) → w q a r ≡ k a r + k a r
  e a r = proj₂ (ev a r)
  swap : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  swap a b c d = P.trans (NP.+-assoc a b (c + d)) (P.trans (P.cong (λ z → a + z) (P.trans (P.sym (NP.+-assoc b c d))
    (P.trans (P.cong (λ z → z + d) (NP.+-comm b c)) (NP.+-assoc c b d)))) (P.sym (NP.+-assoc a c (b + d))))

inert-system : ∀ {d q} (pp : Prime (base q)) → (∀ x → ¬ (+ base q ∣ x *ᶻ x -ᶻ d)) → ValSystem d q
inert-system pp nr = halved-system pp (λ a r → proj₁ (I.Inert.inert-valuation pp nr a r) , proj₁ (proj₂ (I.Inert.inert-valuation pp nr a r)))
