{-# OPTIONS --safe --without-K #-}
-- Entry bounds give operator bounds, and powers of a matrix multiply.
--   `entry-operator`: if |Aᵢⱼ| ≤ E for all entries of an n × n matrix A, then ‖Av‖² ≤ n²E²‖v‖²;
--   `power-+`: Mⁱ·Mᵗ = M^(i+t).
-- Proof of `entry-operator`: (Av)ᵢ² ≤ ‖Aᵢ‖²‖v‖² by Cauchy–Schwarz, and ‖Aᵢ‖² ≤ nE².
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)

module Matrix.SharpTraceOperator (K : DiscreteOrderedField) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Algebra.Bundles using (CommutativeRing)
open Facts K
open import Matrix.Base (CommutativeRing.semiring commutativeRing)
  using (sum; sum-cong-≋; I; _·_; _≋_; ·-identityʳ; ·-assoc; ·-cong; ≋-refl; ≋-trans; ≋-sym; *-distribʳ-sum)
open import Matrix.OrderedSymmetricFormDiagonal K using (dot)
open import Matrix.TraceSquareBound K using (Vec; apply; norm2; norm2-nonneg; sum-nonneg; dot-cauchy-schwarz; power)
open import Algebra.GraeffeGrowthBound K using (∣_∣; abs-cases; abs-nonneg)
import Probability.Order
open Probability.Order.Properties (CommutativeRing.commutativeSemiring commutativeRing) ordered using (sum-mono)

private
  variable n : ℕ

abs-sq : ∀ a → ∣ a ∣ * ∣ a ∣ ≡ a * a
abs-sq a with abs-cases a
... | inj₁ e = cong₂ _*_ e e
... | inj₂ e = trans (cong₂ _*_ e e) (solve 1 (λ a → :- a :* :- a := a :* a) refl a)

sq-le : ∀ {a E} → ∣ a ∣ ≤ E → a * a ≤ E * E
sq-le {a} {E} h = subst (_≤ E * E) (abs-sq a)
  (≤-trans (*-mono-nonneg (abs-nonneg a) h) (subst₂ _≤_ (*-comm E ∣ a ∣) refl (*-mono-nonneg (≤-trans (abs-nonneg a) h) h)))

sum-const : ∀ n x → sum {n} (λ _ → x) ≡ sum {n} (λ _ → 1#) * x
sum-const n x = trans (sum-cong-≋ {n} (λ _ → sym (*-identityˡ x))) (sym (*-distribʳ-sum {n} x (λ _ → 1#)))

entry-operator : (A : Fin n → Fin n → Carrier) (E : Carrier) → (∀ i j → ∣ A i j ∣ ≤ E) →
  ∀ v → norm2 (apply A v) ≤ sum {n} (λ _ → 1#) * (sum {n} (λ _ → 1#) * (E * E)) * norm2 v
entry-operator {n} A E h v = ≤-trans (sum-mono row)
  (≤-reflexive (trans (sum-const n _) (sym (*-assoc nF (nF * (E * E)) (norm2 v)))))
  where
  nF = sum {n} (λ _ → 1#)
  row : ∀ i → apply A v i * apply A v i ≤ nF * (E * E) * norm2 v
  row i = ≤-trans (dot-cauchy-schwarz (A i) v)
    (subst₂ _≤_ (*-comm (norm2 v) _) (*-comm (norm2 v) _) (*-mono-nonneg (norm2-nonneg v)
      (≤-trans (sum-mono (λ j → sq-le (h i j))) (≤-reflexive (sum-const n (E * E))))))

power-+ : (M : Fin n → Fin n → Carrier) → ∀ i t → power M i · power M t ≋ power M (i ℕ.+ t)
power-+ M i zero = ≋-trans (·-identityʳ (power M i)) (λ a b → cong (λ k → power M k a b) (sym (NP.+-identityʳ i)))
power-+ M i (suc t) = ≋-trans (≋-sym (·-assoc (power M i) (power M t) M))
  (≋-trans (·-cong (power-+ M i t) (≋-refl {A = M})) (λ a b → cong (λ k → power M k a b) (sym (NP.+-suc i t))))
