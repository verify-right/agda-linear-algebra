{-# OPTIONS --safe --without-K #-}
-- Associated graded of a filtration-preserving matrix.
-- Coordinates of Rⁿ carry a grade (`grade : Fin n → ℕ`). A matrix A preserves the filtration when A i j = 0 whenever
-- grade i < grade j (column j of the matrix is supported on grades ≤ grade j). Its induced map on the associated graded keeps
-- the entries between coordinates of equal grade:  gr A i j = A i j if grade i = grade j, else 0.
-- Laws, over any commutative semiring: gr I = I (`gr-I`); preserving matrices are closed under product (`·-preserves`);
-- gr (A·B) = gr A · gr B (`gr-·`); hence if A·B = I with A, B preserving then gr A · gr B = I (`gr-inverse`).
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.GradedMap {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Data.Nat.Base as ℕ using (ℕ; _<_)
open import Data.Nat.Properties using (<-cmp; _≟_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (⌊_⌋)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_)
open import Tensor.Finite R using (Matrix; _·_; I; sum; sum-cong-≋; sum-zero; _≋_)
open import Matrix.IdentityBlocks semiring using (I-off)
open import Relation.Binary.Reasoning.Setoid setoid

module _ {n} (grade : Fin n → ℕ) where

  Preserves : Matrix n n → Set ℓ
  Preserves A = ∀ i j → grade i < grade j → A i j ≈ 0#

  gr : Matrix n n → Matrix n n
  gr A i j = if ⌊ grade i ≟ grade j ⌋ then A i j else 0#

  gr-same : ∀ A i j → grade i ≡ grade j → gr A i j ≈ A i j
  gr-same A i j e with grade i ≟ grade j
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne e)

  gr-diff : ∀ A i j → grade i ≢ grade j → gr A i j ≈ 0#
  gr-diff A i j ne with grade i ≟ grade j
  ... | yes e = ⊥-elim (ne e)
  ... | no _ = refl

  private
    -- Termwise comparison for entries of preserving matrices.
    term : ∀ {A B : Matrix n n} → Preserves A → Preserves B → ∀ i j k → grade i ≡ grade j →
      A i k * B k j ≈ gr A i k * gr B k j
    term {A} {B} pA pB i j k eq with <-cmp (grade i) (grade k)
    ... | tri< lt ne _ = trans (trans (*-cong (pA i k lt) refl) (zeroˡ _)) (sym (trans (*-cong (gr-diff A i k ne) refl) (zeroˡ _)))
    ... | tri≈ _ e _ = *-cong (sym (gr-same A i k e)) (sym (gr-same B k j (≡.trans (≡.sym e) eq)))
    ... | tri> _ ne gt = trans (trans (*-cong refl (pB k j (≡.subst (grade k <_) eq gt))) (zeroʳ _))
                                (sym (trans (*-cong (gr-diff A i k ne) refl) (zeroˡ _)))

    -- Mixed grades: every term of the graded product vanishes.
    term-zero : ∀ (A B : Matrix n n) i j k → grade i ≢ grade j → gr A i k * gr B k j ≈ 0#
    term-zero A B i j k ne = go (grade i ≟ grade k) (grade k ≟ grade j)
      where
      go : Dec (grade i ≡ grade k) → Dec (grade k ≡ grade j) → gr A i k * gr B k j ≈ 0#
      go (yes e₁) (yes e₂) = ⊥-elim (ne (≡.trans e₁ e₂))
      go (no n₁) _ = trans (*-cong (gr-diff A i k n₁) refl) (zeroˡ _)
      go (yes _) (no n₂) = trans (*-cong refl (gr-diff B k j n₂)) (zeroʳ _)

  gr-· : ∀ {A B} → Preserves A → Preserves B → gr (A · B) ≋ gr A · gr B
  gr-· {A} {B} pA pB i j with grade i ≟ grade j
  ... | yes e = sum-cong-≋ {n} (λ k → term pA pB i j k e)
  ... | no ne = sym (trans (sum-cong-≋ {n} (λ k → term-zero A B i j k ne)) (sum-zero n))

  ·-preserves : ∀ {A B} → Preserves A → Preserves B → Preserves (A · B)
  ·-preserves {A} {B} pA pB i j lt = trans (sum-cong-≋ {n} term₀) (sum-zero n)
    where
    term₀ : ∀ k → A i k * B k j ≈ 0#
    term₀ k with <-cmp (grade i) (grade k)
    ... | tri< l _ _ = trans (*-cong (pA i k l) refl) (zeroˡ _)
    ... | tri≈ _ e _ = trans (*-cong refl (pB k j (≡.subst (_< grade j) e lt))) (zeroʳ _)
    ... | tri> _ _ g = trans (*-cong refl (pB k j (NP.<-trans g lt))) (zeroʳ _)

  -- The identity.
  I-preserves : Preserves I
  I-preserves i j lt = I-off i j (λ e → NP.<-irrefl (≡.cong grade e) lt)

  gr-I : gr I ≋ I {n}
  gr-I i j with grade i ≟ grade j
  ... | yes _ = refl
  ... | no ne = sym (I-off i j (λ e → ne (≡.cong grade e)))

  -- If A·B = I with A and B preserving, the graded parts are inverse: gr A · gr B = I.
  gr-inverse : ∀ {A B} → Preserves A → Preserves B → A · B ≋ I {n} → gr A · gr B ≋ I {n}
  gr-inverse {A} {B} pA pB AB i j = trans (sym (gr-· {A} {B} pA pB i j)) (trans (gr-cong i j) (gr-I i j))
    where
    gr-cong : ∀ i j → gr (A · B) i j ≈ gr I i j
    gr-cong i j with grade i ≟ grade j
    ... | yes _ = AB i j
    ... | no _ = refl
