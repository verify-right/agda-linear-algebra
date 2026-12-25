{-# OPTIONS --safe --without-K #-}
-- Distinct values of a nondecreasing sequence sum to at least its first terms.
--
-- If e : ℕ → ℕ is nondecreasing and f : Fin n → Fin N is injective, then
--   e 0 + e 1 + … + e (n−1)  ≤  Σᵤ e (f u)          (`initial-sum-≤`).
-- Induction on N: if 0 is not in the image, shift every value down by one
-- and use e(j) ≤ e(j+1); if f u₀ = 0, remove u₀ (`Σ-remove`), which
-- contributes e 0, and apply the induction hypothesis to e ∘ suc.
-- Used for the pigeonhole step of the generator bound: a square minor of
-- [D ; G] with k rows from G omits at most k diagonal entries, and the omitted
-- exponents sum to at most the k largest (see `Algebra.StackedMinorDivisor`).
--
-- Σ n h is the standard library's sum over Fin n. Its laws for natural
-- numbers: congruence (`Σ-cong`), a constant sum (`Σ-const`), monotonicity (`Σ-mono`).
module Fin.InjectiveSum where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; zero; suc; punchIn; toℕ)
open import Data.Fin.Properties using (punchInᵢ≢i; punchIn-injective; any?; _≟_)
open import Data.Product.Base using (Σ-syntax; ∃; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl; cong; sym; trans)
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum; sum-cong-≗)

Σ : (n : ℕ) → (Fin n → ℕ) → ℕ
Σ n h = sum {n} h

Σ-cong : ∀ n {g h : Fin n → ℕ} → (∀ j → g j ≡ h j) → Σ n g ≡ Σ n h
Σ-cong n eq = sum-cong-≗ {n} eq

Σ-const : ∀ n c → Σ n (λ _ → c) ≡ n ℕ.* c
Σ-const zero c = refl
Σ-const (suc n) c = cong (c +_) (Σ-const n c)

Σ-mono : ∀ n {g h : Fin n → ℕ} → (∀ j → g j ≤ h j) → Σ n g ≤ Σ n h
Σ-mono zero le = z≤n
Σ-mono (suc n) le = NP.+-mono-≤ (le zero) (Σ-mono n (λ j → le (suc j)))

-- Removing the term at u.
Σ-remove : ∀ n (g : Fin (suc n) → ℕ) (u : Fin (suc n)) →
  Σ (suc n) g ≡ g u + Σ n (λ v → g (punchIn u v))
Σ-remove n g zero = refl
Σ-remove (suc n) g (suc u) = trans (cong (g zero +_) (Σ-remove n (λ j → g (suc j)) u))
  (swap (g zero) (g (suc u)) (Σ n (λ v → g (suc (punchIn u v)))))
  where
  swap : ∀ a b s → a + (b + s) ≡ b + (a + s)
  swap a b s = trans (sym (NP.+-assoc a b s)) (trans (cong (_+ s) (NP.+-comm a b)) (NP.+-assoc b a s))

-- A value other than 0 is a successor.
unsuc : ∀ {N} (x : Fin (suc N)) → x ≢ zero → ∃ λ y → x ≡ suc y
unsuc zero nz = ⊥-elim (nz refl)
unsuc (suc y) nz = y , refl

initial-sum-≤ : ∀ N n (e : ℕ → ℕ) → (∀ a b → a ≤ b → e a ≤ e b) →
  (f : Fin n → Fin N) → (∀ u v → f u ≡ f v → u ≡ v) →
  Σ n (λ j → e (toℕ j)) ≤ Σ n (λ u → e (toℕ (f u)))
initial-sum-≤ zero zero e mono f inj = z≤n
initial-sum-≤ zero (suc n) e mono f inj = ⊥-elim (case (f zero))
  where case : Fin zero → _
        case ()
initial-sum-≤ (suc N) n e mono f inj with any? (λ u → f u ≟ zero)
... | no none = NP.≤-trans (Σ-mono n (λ j → mono _ _ (NP.n≤1+n _)))
      (NP.≤-trans (initial-sum-≤ N n (λ a → e (suc a)) (λ a b h → mono _ _ (s≤s h)) f′ inj′)
        (NP.≤-reflexive (Σ-cong n (λ u → cong (λ x → e (toℕ x)) (sym (proj₂ (g u)))))) )
  where
  g : ∀ u → ∃ λ y → f u ≡ suc y
  g u = unsuc (f u) (λ eq → none (u , eq))
  f′ : Fin n → Fin N
  f′ u = proj₁ (g u)
  inj′ : ∀ u v → f′ u ≡ f′ v → u ≡ v
  inj′ u v eq = inj u v (trans (proj₂ (g u)) (trans (cong suc eq) (sym (proj₂ (g v)))))
initial-sum-≤ (suc N) zero e mono f inj | yes ()
initial-sum-≤ (suc N) (suc n) e mono f inj | yes (u₀ , f0) =
  P.subst₂ _≤_ (sym lhs) (sym rhs) (NP.+-monoʳ-≤ (e 0) ih)
  where
  nz : ∀ v → f (punchIn u₀ v) ≢ zero
  nz v eq = punchInᵢ≢i u₀ v (inj _ _ (trans eq (sym f0)))
  g : ∀ v → ∃ λ y → f (punchIn u₀ v) ≡ suc y
  g v = unsuc (f (punchIn u₀ v)) (nz v)
  f′ : Fin n → Fin N
  f′ v = proj₁ (g v)
  inj′ : ∀ v w → f′ v ≡ f′ w → v ≡ w
  inj′ v w eq = punchIn-injective u₀ v w
    (inj _ _ (trans (proj₂ (g v)) (trans (cong suc eq) (sym (proj₂ (g w))))))
  ih = initial-sum-≤ N n (λ a → e (suc a)) (λ a b h → mono _ _ (s≤s h)) f′ inj′
  lhs : Σ (suc n) (λ j → e (toℕ j)) ≡ e 0 + Σ n (λ j → e (suc (toℕ j)))
  lhs = refl
  rhs : Σ (suc n) (λ u → e (toℕ (f u))) ≡ e 0 + Σ n (λ v → e (suc (toℕ (f′ v))))
  rhs = trans (Σ-remove n (λ u → e (toℕ (f u))) u₀)
    (P.cong₂ _+_ (cong (λ x → e (toℕ x)) f0)
      (Σ-cong n (λ v → cong (λ x → e (toℕ x)) (proj₂ (g v)))))
