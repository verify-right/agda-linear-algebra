{-# OPTIONS --safe --without-K #-}
-- The trace form of a finite free commutative algebra.
--
-- For an algebra with structure constants cᵢⱼᵏ (`Algebra.FiniteFree.Table`)
-- the form (x, y) ↦ Tr(x y) is bilinear: with the Gram matrix
--   Gᵢⱼ = Σₖₗ cᵢₗₖ · cⱼₖₗ  (= Tr(eᵢ eⱼ))
-- one has Tr(x y) = Σᵢⱼ xᵢ Gᵢⱼ yⱼ (`trace-form`). The proof expands the
-- regular representations M x, M y entrywise and reorders four finite sums.
-- Consequences for the discriminant are in `Algebra.FiniteFree.Discriminant`.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.FiniteFree.TraceForm {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.FiniteFree R
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)

private
  sum-mul-sum : ∀ {n} (f g : Fin n → Carrier) →
    sum {n} f * sum {n} g ≈ sum {n} (λ i → sum {n} (λ j → f i * g j))
  sum-mul-sum {n} f g = trans (*-distribʳ-sum {n} (sum {n} g) f)
    (sum-cong-≋ {n} (λ i → *-distribˡ-sum {n} (f i) g))

  -- sum over k, l, i, j  ↦  sum over i, j, k, l
  reorder : ∀ {n} (F : Fin n → Fin n → Fin n → Fin n → Carrier) →
    sum {n} (λ k → sum {n} (λ l → sum {n} (λ i → sum {n} (λ j → F k l i j)))) ≈
    sum {n} (λ i → sum {n} (λ j → sum {n} (λ k → sum {n} (λ l → F k l i j))))
  reorder {n} F = begin
    sum {n} (λ k → sum {n} (λ l → sum {n} (λ i → sum {n} (λ j → F k l i j))))
      ≈⟨ sum-cong-≋ {n} (λ k → ∑-comm {n} {n} (λ l i → sum {n} (λ j → F k l i j))) ⟩
    sum {n} (λ k → sum {n} (λ i → sum {n} (λ l → sum {n} (λ j → F k l i j))))
      ≈⟨ ∑-comm {n} {n} (λ k i → sum {n} (λ l → sum {n} (λ j → F k l i j))) ⟩
    sum {n} (λ i → sum {n} (λ k → sum {n} (λ l → sum {n} (λ j → F k l i j))))
      ≈⟨ sum-cong-≋ {n} (λ i → sum-cong-≋ {n} (λ k → ∑-comm {n} {n} (λ l j → F k l i j))) ⟩
    sum {n} (λ i → sum {n} (λ k → sum {n} (λ j → sum {n} (λ l → F k l i j))))
      ≈⟨ sum-cong-≋ {n} (λ i → ∑-comm {n} {n} (λ k j → sum {n} (λ l → F k l i j))) ⟩
    sum {n} (λ i → sum {n} (λ j → sum {n} (λ k → sum {n} (λ l → F k l i j)))) ∎

module _ {n : ℕ} (T : Table n) where
  open Table T

  -- Gram matrix of the trace form in the basis e₁ … eₙ.
  gram : Matrix n n
  gram i j = sum {n} (λ k → sum {n} (λ l → c-const i l k * c-const j k l))

  private
    pull : ∀ (a : Carrier) (g : Fin n → Fin n → Carrier) →
      sum {n} (λ k → sum {n} (λ l → a * g k l)) ≈ a * sum {n} (λ k → sum {n} (λ l → g k l))
    pull a g = trans (sum-cong-≋ {n} (λ k → sym (*-distribˡ-sum {n} a (g k))))
                     (sym (*-distribˡ-sum {n} a (λ k → sum {n} (λ l → g k l))))

  trace-form : (x y : El n) →
    trace′ T (_⊙_ T x y) ≈ sum {n} (λ i → sum {n} (λ j → x i * gram i j * y j))
  trace-form x y = begin
    trace′ T (_⊙_ T x y)
      ≈⟨ sum-cong-≋ {n} (λ k → M-mul T x y k k) ⟩
    sum {n} (λ k → sum {n} (λ l → M T x k l * M T y l k))
      ≈⟨ sum-cong-≋ {n} (λ k → sum-cong-≋ {n} (λ l → sum-mul-sum {n} (λ i → x i * c-const i l k) (λ j → y j * c-const j k l))) ⟩
    sum {n} (λ k → sum {n} (λ l → sum {n} (λ i → sum {n} (λ j → F k l i j))))
      ≈⟨ reorder F ⟩
    sum {n} (λ i → sum {n} (λ j → sum {n} (λ k → sum {n} (λ l → F k l i j))))
      ≈⟨ sum-cong-≋ {n} (λ i → sum-cong-≋ {n} (λ j →
           trans (sum-cong-≋ {n} (λ k → sum-cong-≋ {n} (λ l →
                    solve 4 (λ a b p q → (a :* p) :* (b :* q) := (a :* b) :* (p :* q)) refl (x i) (y j) (c-const i l k) (c-const j k l))))
           (trans (pull (x i * y j) (λ k l → c-const i l k * c-const j k l))
                  (solve 3 (λ a b g → (a :* b) :* g := a :* g :* b) refl (x i) (y j) (gram i j))))) ⟩
    sum {n} (λ i → sum {n} (λ j → x i * gram i j * y j)) ∎
    where
    F : Fin n → Fin n → Fin n → Fin n → Carrier
    F k l i j = (x i * c-const i l k) * (y j * c-const j k l)
