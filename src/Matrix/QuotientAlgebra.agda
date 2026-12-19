{-# OPTIONS --safe --without-K #-}
-- Column algebra compatible with congruence modulo M: adding a column, scaling by a ring element, negation, and
-- equal columns. These are the operations that make the quotient Rᵐ / M·Rⁿ a module.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §1 (quotient modules).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.QuotientAlgebra {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_)
open import Matrix.Base semiring
open import Matrix.QuotientRelation R
open import Data.Integer.Base using (+_)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)

-- s·x, entrywise
infixr 7 _◇_
_◇_ : ∀ {m} → Carrier → Col m → Col m
(s ◇ x) i j = s * x i j

-- −x as (−1)·x, so that matrices commute with negation by `mul-◇`.
negc : ∀ {m} → Col m → Col m
negc x = (- 1#) ◇ x

mul-◇ : ∀ {p m} (Φ : Matrix p m) s (x : Col m) → Φ · (s ◇ x) ≋ s ◇ (Φ · x)
mul-◇ {m = m} Φ s x i j = trans (sum-cong-≋ {m} (λ l → trans (sym (*-assoc (Φ i l) s (x l j)))
  (trans (*-cong (*-comm (Φ i l) s) refl) (*-assoc s (Φ i l) (x l j)))))
  (sym (*-distribˡ-sum {m} s (λ l → Φ i l * x l j)))

◇-⊞ : ∀ {m} s (x y : Col m) → s ◇ (x ⊞ y) ≋ s ◇ x ⊞ s ◇ y
◇-⊞ s x y i j = distribˡ s (x i j) (y i j)

-- equal columns are congruent
cong-≋ : ∀ {m n} (M : Matrix m n) {v w : Col m} → v ≋ w → Cong M v w
cong-≋ M e = O , λ i j → trans (e i j) (sym (trans (+-cong refl (·-zeroʳ M i j)) (+-identityʳ _)))

cong-add : ∀ {m n} {M : Matrix m n} {x y : Col m} → Cong M x y → ∀ c → Cong M (x ⊞ c) (y ⊞ c)
cong-add {M = M} (z , p) c = z , λ i j → trans (+-cong (p i j) refl)
  (trans (+-assoc _ _ _) (trans (+-cong refl (+-comm _ _)) (sym (+-assoc _ _ _))))

cong-◇ : ∀ {m n} {M : Matrix m n} s {x y : Col m} → Cong M x y → Cong M (s ◇ x) (s ◇ y)
cong-◇ {M = M} s (z , p) = (s ◇ z) , λ i j →
  trans (*-cong refl (p i j)) (trans (distribˡ s _ _) (+-cong refl (sym (mul-◇ M s z i j))))

cong-neg-inverse : ∀ {m n} (M : Matrix m n) (x : Col m) → Cong M (x ⊞ negc x) O
cong-neg-inverse M x = cong-≋ M (λ i j → solve 1 (λ x → x :+ (:- con (+ 1)) :* x := con (+ 0)) refl (x i j))

-- Replace either side of a congruence by an equal column.
cong-≋ˡ : ∀ {m n} {M : Matrix m n} {v v′ w : Col m} → v ≋ v′ → Cong M v w → Cong M v′ w
cong-≋ˡ {M = M} e = cong-resp {M = M} {M′ = M} (λ _ _ → refl) e (λ _ _ → refl)

cong-≋ʳ : ∀ {m n} {M : Matrix m n} {v w w′ : Col m} → w ≋ w′ → Cong M v w → Cong M v w′
cong-≋ʳ {M = M} e = cong-resp {M = M} {M′ = M} (λ _ _ → refl) (λ _ _ → refl) e
