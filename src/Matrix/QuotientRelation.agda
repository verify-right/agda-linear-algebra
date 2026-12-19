{-# OPTIONS --safe --without-K #-}
-- Congruence modulo the column space of a matrix.
--
-- For M : Matrix m n over a commutative ring, two columns v, w are congruent modulo M when v = w + M·z for some
-- column z: they have the same class in the quotient module Rᵐ / M·Rⁿ. The relation is an equivalence
-- (`cong-refl`, `cong-sym`, `cong-trans`) and is invariant under invertible changes of basis:
-- v ≡ w mod M  ⇔  U·v ≡ U·w mod U·M·V for invertible U and V (`cong-equivalent`). So the quotient module of M is
-- isomorphic to that of its Smith form.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §7 (the module Rᵐ/M·Rⁿ and the invariance of its
-- isomorphism class under equivalence of M).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.QuotientRelation {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Matrix.Base semiring
open import Matrix.Equivalence R
open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+)

Col : ℕ → Set r
Col m = Matrix m 1

infixl 6 _⊞_
_⊞_ : ∀ {m n} → Matrix m n → Matrix m n → Matrix m n
(A ⊞ B) i j = A i j + B i j

⊞-cong : ∀ {m n} {A A′ B B′ : Matrix m n} → A ≋ A′ → B ≋ B′ → A ⊞ B ≋ A′ ⊞ B′
⊞-cong e f i j = +-cong (e i j) (f i j)

·-distribˡ : ∀ {m k n} (A : Matrix m k) (B C : Matrix k n) → A · (B ⊞ C) ≋ A · B ⊞ A · C
·-distribˡ {k = k} A B C i j = trans (sum-cong-≋ {k} (λ l → distribˡ (A i l) (B l j) (C l j))) (∑-distrib-+ {k} _ _)

-- v ≡ w mod M
Cong : ∀ {m n} → Matrix m n → Col m → Col m → Set (r ⊔ ℓ)
Cong {n = n} M v w = ∃ λ (z : Col n) → v ≋ w ⊞ M · z

cong-trans : ∀ {m n} {M : Matrix m n} {u v w : Col m} → Cong M u v → Cong M v w → Cong M u w
cong-trans {M = M} (y , p) (z , q) = (z ⊞ y) , λ i j →
  trans (p i j) (trans (+-cong (q i j) refl) (trans (+-assoc _ _ _) (+-cong refl (sym (·-distribˡ M z y i j)))))

negᴹ : ∀ {m n} → Matrix m n → Matrix m n
negᴹ A i j = - A i j

cong-refl : ∀ {m n} {M : Matrix m n} {v : Col m} → Cong M v v
cong-refl {M = M} {v} = O , λ i j → sym (trans (+-cong refl (·-zeroʳ M i j)) (+-identityʳ _))

cong-sym : ∀ {m n} {M : Matrix m n} {v w : Col m} → Cong M v w → Cong M w v
cong-sym {M = M} {v} {w} (z , p) = negᴹ z , λ i j →
  sym (trans (+-cong (p i j) refl)
    (trans (+-assoc _ _ _)
      (trans (+-cong refl (sym (·-distribˡ M z (negᴹ z) i j)))
        (trans (+-cong refl (trans (·-cong {A = M} {A′ = M} {B = z ⊞ negᴹ z} {B′ = O} (λ _ _ → refl) (λ _ _ → -‿inverseʳ _) i j) (·-zeroʳ M i j)))
          (+-identityʳ _)))))

cong-resp : ∀ {m n} {M M′ : Matrix m n} {v v′ w w′ : Col m} → M ≋ M′ → v ≋ v′ → w ≋ w′ → Cong M v w → Cong M′ v′ w′
cong-resp {M = M} {M′} {v} {v′} {w} {w′} e a b (z , p) = z , λ i j →
  trans (sym (a i j)) (trans (p i j) (+-cong (b i j) (·-cong {B = z} {B′ = z} e (λ _ _ → refl) i j)))

-- Left multiplication by any U maps congruent columns to congruent columns.
cong-left : ∀ {m k n} (U : Matrix k m) {M : Matrix m n} {v w : Col m} → Cong M v w → Cong (U · M) (U · v) (U · w)
cong-left U {M} {v} {w} (z , p) = z , λ i j →
  trans (·-cong {A = U} {A′ = U} ≋-refl p i j)
    (trans (·-distribˡ U w (M · z) i j) (+-cong refl (sym (·-assoc U M z i j))))
  where
    ≋-refl′ : ∀ {a b} {A : Matrix a b} → A ≋ A
    ≋-refl′ _ _ = refl

-- Right multiplication: congruence modulo M·V implies congruence modulo M.
cong-right : ∀ {m n k} {M : Matrix m n} (V : Matrix n k) {v w : Col m} → Cong (M · V) v w → Cong M v w
cong-right {M = M} V (z , p) = (V · z) , λ i j → trans (p i j) (+-cong refl (·-assoc M V z i j))

-- Conversely, for invertible V.
cong-right⁻ : ∀ {m n} {M : Matrix m n} {V : Matrix n n} → Invertible V → ∀ {v w : Col m} → Cong M v w → Cong (M · V) v w
cong-right⁻ {M = M} {V} inv {v} {w} c = cong-right (inverse inv) {v} {w} (cong-resp (≋-sym back) refl′ refl′ c)
  where
    refl′ : ∀ {a b} {A : Matrix a b} → A ≋ A
    refl′ _ _ = refl
    back : (M · V) · inverse inv ≋ M
    back = ≋-trans (·-assoc M V (inverse inv)) (≋-trans (·-cong refl′ (right inv)) (·-identityʳ M))

-- Invariance under equivalence U·M·V = B: congruence modulo M becomes congruence modulo B after applying U.
cong-equivalent : ∀ {m n} {M B : Matrix m n} (E : Equivalent M B) → ∀ {v w : Col m} →
  Cong M v w → Cong B (left-factor E · v) (left-factor E · w)
cong-equivalent E c = cong-resp (certificate E) refl′ refl′ (cong-right⁻ (right-invertible E) (cong-left (left-factor E) c))
  where
    refl′ : ∀ {a b} {A : Matrix a b} → A ≋ A
    refl′ _ _ = refl

-- The converse: congruence modulo U·M·V (after applying U) gives congruence modulo M.
cong-equivalent⁻ : ∀ {m n} {M B : Matrix m n} (E : Equivalent M B) → ∀ {v w : Col m} →
  Cong B (left-factor E · v) (left-factor E · w) → Cong M v w
cong-equivalent⁻ {M = M} E {v} {w} c = cong-right (right-factor E) (cong-resp back undo undo (cong-left (inverse Ui) (cong-resp (≋-sym (certificate E)) refl′ refl′ c)))
  where
    Ui = left-invertible E
    refl′ : ∀ {a b} {A : Matrix a b} → A ≋ A
    refl′ _ _ = refl
    back : inverse Ui · (left-factor E · M · right-factor E) ≋ M · right-factor E
    back = ≋-trans (·-cong refl′ (·-assoc (left-factor E) M (right-factor E)))
      (≋-trans (≋-sym (·-assoc (inverse Ui) (left-factor E) (M · right-factor E)))
        (≋-trans (·-cong (left Ui) refl′) (·-identityˡ _)))
    undo : ∀ {x : Col _} → inverse Ui · (left-factor E · x) ≋ x
    undo {x} = ≋-trans (≋-sym (·-assoc (inverse Ui) (left-factor E) x)) (≋-trans (·-cong (left Ui) refl′) (·-identityˡ x))
