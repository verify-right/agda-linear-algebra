{-# OPTIONS --safe --without-K #-}
-- Sums over Fin (m + k) split into a head of m terms and a tail of k terms,
-- and the exponent sums of `Algebra.StackedMinorBound.shift`.
--
-- With S e m = e 0 + … + e (m−1) and shift e k the sequence 0,…,0 (k zeros), e 0, e 1, …:
--   Σ_{j < m+k} e j = S e m + (e m + … + e (m+k−1))       (`Σ-add`),
--   Σ_{j < m+k} shift e k j = S e m                       (`shift-sum`).
-- Hence S e (m+k) = (sum of the m smallest) + (sum of the k largest) for e nondecreasing.
module Fin.ExponentSums where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc; toℕ; _↑ˡ_; _↑ʳ_)
import Relation.Binary.PropositionalEquality as P
open import Data.Empty using (⊥-elim)
open P using (_≡_; refl; cong; trans; sym)
open import Fin.InjectiveSum using (Σ)

-- ê: the exponent sequence with k zeros placed first.
shift : (ℕ → ℕ) → ℕ → ℕ → ℕ
shift e zero j = e j
shift e (suc k) zero = 0
shift e (suc k) (suc j) = shift e k j

shift-lt : ∀ e k j → j ℕ.< k → shift e k j P.≡ 0
shift-lt e (suc k) zero lt = P.refl
shift-lt e (suc k) (suc j) (s≤s lt) = shift-lt e k j lt

shift-ge : ∀ e k a → shift e k (k + a) P.≡ e a
shift-ge e zero a = P.refl
shift-ge e (suc k) a = shift-ge e k a

shift-mono : ∀ e → (∀ a b → a ≤ b → e a ≤ e b) → ∀ k a b → a ≤ b → shift e k a ≤ shift e k b
shift-mono e m zero a b le = m a b le
shift-mono e m (suc k) zero b le = z≤n
shift-mono e m (suc k) (suc a) (suc b) (s≤s le) = shift-mono e m k a b le


Sx : (ℕ → ℕ) → ℕ → ℕ
Sx e m = Σ m (λ x → e (toℕ x))

Σ-add : ∀ m k (f : Fin (m + k) → ℕ) →
  Σ (m + k) f ≡ Σ m (λ x → f (x ↑ˡ k)) + Σ k (λ y → f (m ↑ʳ y))
Σ-add zero k f = refl
Σ-add (suc m) k f = trans (cong (f zero +_) (Σ-add m k (λ j → f (suc j))))
  (sym (NP.+-assoc (f zero) _ _))

-- The first n = m + k terms of 0,…,0 (k zeros), e 0, e 1, … sum to S e m.
shift-sum : ∀ e k m n → n ≡ m + k → Σ n (λ x → shift e k (toℕ x)) ≡ Sx e m
shift-sum e zero m n eq = P.subst (λ n → Σ n (λ x → e (toℕ x)) ≡ Sx e m) (sym (trans eq (NP.+-identityʳ m))) refl
shift-sum e (suc k) m zero eq = ⊥-elim (NP.1+n≢0 (trans (sym (NP.+-suc m k)) (sym eq)))
shift-sum e (suc k) m (suc n) eq = shift-sum e k m n (NP.suc-injective (trans eq (NP.+-suc m k)))
