{-# OPTIONS --safe --without-K #-}
-- Horizontal concatenation [A | B] of matrices with the same rows, and congruence modulo it.
--
-- (hcat A B)·z = A·(first a entries of z) + B·(last b entries of z) (`hcat-mul`). Hence v ≡ w modulo [A | B] exactly
-- when v = w + A·z₁ + B·z₂ for some columns z₁, z₂ (`cong-hcat⇒`, `cong-hcat⇐`): the quotient Rᵐ / (im A + im B).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §4 (sum of submodules, images of block maps).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.ColumnConcat {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (splitAt-↑ˡ; splitAt-↑ʳ)
open import Data.Sum.Base using ([_,_]′; inj₁; inj₂)
open import Data.Product.Base using (∃; _,_)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring
open import Matrix.QuotientRelation R using (Col; _⊞_; ·-distribˡ)
open import Polynomial.FinSum R using (sum-split)

hcat : ∀ {m a b} → Matrix m a → Matrix m b → Matrix m (a ℕ.+ b)
hcat {a = a} A B i j = [ A i , B i ]′ (splitAt a j)

hcat-left : ∀ {m a b} (A : Matrix m a) (B : Matrix m b) i l → hcat A B i (l ↑ˡ b) ≈ A i l
hcat-left {a = a} {b} A B i l rewrite splitAt-↑ˡ a l b = refl

hcat-right : ∀ {m a b} (A : Matrix m a) (B : Matrix m b) i l → hcat A B i (a ↑ʳ l) ≈ B i l
hcat-right {a = a} {b} A B i l rewrite splitAt-↑ʳ a b l = refl

-- the first a and last b entries of a column of length a + b
top : ∀ {a b} → Col (a ℕ.+ b) → Col a
top {b = b} z l j = z (l ↑ˡ b) j

bot : ∀ {a b} → Col (a ℕ.+ b) → Col b
bot {a} z l j = z (a ↑ʳ l) j

-- the column [z₁ ; z₂]
vcat : ∀ {a b} → Col a → Col b → Col (a ℕ.+ b)
vcat {a} z₁ z₂ l j = [ (λ t → z₁ t j) , (λ t → z₂ t j) ]′ (splitAt a l)

hcat-mul : ∀ {m a b} (A : Matrix m a) (B : Matrix m b) (z : Col (a ℕ.+ b)) i j →
  (hcat A B · z) i j ≈ (A · top z) i j + (B · bot z) i j
hcat-mul {a = a} {b} A B z i j = trans (sum-split a b (λ l → hcat A B i l * z l j))
  (+-cong (sum-cong-≋ {a} (λ l → *-cong (hcat-left A B i l) refl)) (sum-cong-≋ {b} (λ l → *-cong (hcat-right A B i l) refl)))

top-vcat : ∀ {a b} (z₁ : Col a) (z₂ : Col b) l j → top {a} {b} (vcat z₁ z₂) l j ≈ z₁ l j
top-vcat {a} {b} z₁ z₂ l j rewrite splitAt-↑ˡ a l b = refl

bot-vcat : ∀ {a b} (z₁ : Col a) (z₂ : Col b) l j → bot {a} {b} (vcat z₁ z₂) l j ≈ z₂ l j
bot-vcat {a} {b} z₁ z₂ l j rewrite splitAt-↑ʳ a b l = refl

open import Matrix.QuotientRelation R using (Cong)

cong-hcat⇒ : ∀ {m a b} {A : Matrix m a} {B : Matrix m b} {v w : Col m} → Cong (hcat A B) v w →
  ∃ λ (z₁ : Col a) → ∃ λ (z₂ : Col b) → v ≋ (w ⊞ A · z₁) ⊞ B · z₂
cong-hcat⇒ {A = A} {B} {v} {w} (z , p) = top z , bot z , λ i j →
  trans (p i j) (trans (+-cong refl (hcat-mul A B z i j)) (sym (+-assoc _ _ _)))

cong-hcat⇐ : ∀ {m a b} {A : Matrix m a} {B : Matrix m b} {v w : Col m} (z₁ : Col a) (z₂ : Col b) →
  v ≋ (w ⊞ A · z₁) ⊞ B · z₂ → Cong (hcat A B) v w
cong-hcat⇐ {A = A} {B} {v} {w} z₁ z₂ e = vcat z₁ z₂ , λ i j →
  trans (e i j) (trans (+-assoc _ _ _) (+-cong refl (sym (trans (hcat-mul A B (vcat z₁ z₂) i j)
    (+-cong (·-cong {A = A} {A′ = A} {B = top (vcat z₁ z₂)} {B′ = z₁} (λ _ _ → refl) (top-vcat z₁ z₂) i j)
            (·-cong {A = B} {A′ = B} {B = bot (vcat z₁ z₂)} {B′ = z₂} (λ _ _ → refl) (bot-vcat z₁ z₂) i j))))))
