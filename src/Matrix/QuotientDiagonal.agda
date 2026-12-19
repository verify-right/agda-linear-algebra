{-# OPTIONS --safe --without-K #-}
-- Congruence modulo a square diagonal matrix is componentwise: v ≡ w mod diag d exactly when, for every i,
-- vᵢ = wᵢ + dᵢ·xᵢ for some xᵢ. So the quotient module Rᵐ / diag(d)·Rᵐ is the direct sum of the cyclic modules
-- R/(dᵢ). Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §7.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.QuotientDiagonal {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable using (yes; no)
open import Matrix.Base semiring
open import Matrix.QuotientRelation R

diag : ∀ {m} → (Fin m → Carrier) → Matrix m m
diag d i j = I i j * d i

-- (diag d · z) i ≈ dᵢ · zᵢ
diag-apply : ∀ {m} (d : Fin m → Carrier) (z : Col m) i → (diag d · z) i Fin.zero ≈ d i * z i Fin.zero
diag-apply {m} d z i = trans (sum-cong-≋ {m} (λ l → *-assoc (I i l) (d i) (z l Fin.zero)))
  (delta-left i (λ l → d i * z l Fin.zero))

-- Congruence modulo diag d is componentwise.
cong-diag : ∀ {m} (d : Fin m → Carrier) {v w : Col m} → Cong (diag d) v w → ∀ i → ∃ λ x → v i Fin.zero ≈ w i Fin.zero + d i * x
cong-diag d (z , p) i = z i Fin.zero , trans (p i Fin.zero) (+-cong refl (diag-apply d z i))

diag-cong : ∀ {m} (d : Fin m → Carrier) {v w : Col m} → (∀ i → ∃ λ x → v i Fin.zero ≈ w i Fin.zero + d i * x) → Cong (diag d) v w
diag-cong d {v} {w} h = (λ i _ → proj₁ (h i)) , λ { i Fin.zero → trans (proj₂ (h i)) (+-cong refl (sym (diag-apply d (λ i _ → proj₁ (h i)) i))) }

I-diag : ∀ {n} (a : Fin n) → I a a ≈ 1#
I-diag Fin.zero = refl
I-diag (Fin.suc a) = I-diag a

I-off : ∀ {n} {a b : Fin n} → ¬ a P.≡ b → I a b ≈ 0#
I-off {a = Fin.zero} {Fin.zero} ne = ⊥-elim (ne P.refl)
I-off {a = Fin.zero} {Fin.suc b} ne = refl
I-off {a = Fin.suc a} {Fin.zero} ne = refl
I-off {a = Fin.suc a} {Fin.suc b} ne = I-off (λ eq → ne (P.cong Fin.suc eq))

-- A square matrix with vanishing off-diagonal entries is `diag` of its diagonal.
diagonal≋diag : ∀ {m} (D : Matrix m m) → (∀ i j → ¬ i P.≡ j → D i j ≈ 0#) → D ≋ diag (λ i → D i i)
diagonal≋diag D off i j with i ≟ j
... | yes P.refl = sym (trans (*-cong (I-diag i) refl) (*-identityˡ _))
... | no ne = trans (off i j ne) (sym (trans (*-cong (I-off ne) refl) (zeroˡ _)))
