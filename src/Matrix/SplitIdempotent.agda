{-# OPTIONS --safe --without-K #-}
-- Split idempotents of matrices over a semiring, and their absolute universal properties.
--
-- Let i : B → A and p : A → B be matrices (i has a rows and b columns) with p · i = I, and put e = i · p. Then
--   * e is idempotent (`e-idem`);
--   * i equalizes e and the identity: e · i = i, and every f with e · f = f factors as f = i · g with g = p · f,
--     and g is unique (`equalizer-factor`, `equalizer-unique`);
--   * dually p coequalizes e and the identity: every h with h · e = h factors as h = g · p with g = h · i,
--     and g is unique (`coequalizer-factor`, `coequalizer-unique`).
-- The proofs use only associativity, unit laws and congruence of the product. They are therefore preserved by
-- every map F of matrices that respects product and identity (`Preserved.split`: F i, F p again split F e).
-- This is the elementary statement that a split idempotent has an absolute equalizer and coequalizer; no Cauchy
-- completion is used. Reference: F. Borceux, Handbook of Categorical Algebra 1, §6.5 (Cauchy completeness).
open import Algebra.Bundles using (Semiring)
module Matrix.SplitIdempotent {c ℓ} (R : Semiring c ℓ) where

open import Data.Nat.Base using (ℕ)
import Matrix.Base
open import Matrix.Base R using (Matrix; _·_; I; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-cong; ·-assoc; ·-identityˡ; ·-identityʳ)

module _ {a b : ℕ} (i : Matrix a b) (p : Matrix b a) (pi : p · i ≋ I) where

  e : Matrix a a
  e = i · p

  e-idem : e · e ≋ e
  e-idem =
    ≋-trans (·-assoc i p (i · p))
      (·-cong {A = i} ≋-refl
        (≋-trans (≋-sym (·-assoc p i p)) (≋-trans (·-cong pi ≋-refl) (·-identityˡ p))))

  e-i : e · i ≋ i
  e-i = ≋-trans (·-assoc i p i) (≋-trans (·-cong {A = i} ≋-refl pi) (·-identityʳ i))

  p-e : p · e ≋ p
  p-e = ≋-trans (≋-sym (·-assoc p i p)) (≋-trans (·-cong pi ≋-refl) (·-identityˡ p))

  module _ {n : ℕ} where
    -- i is the equalizer of e and I.
    equalizer-factor : ∀ (f : Matrix a n) → e · f ≋ f → i · (p · f) ≋ f
    equalizer-factor f ef = ≋-trans (≋-sym (·-assoc i p f)) ef

    equalizer-unique : ∀ (f : Matrix a n) (g : Matrix b n) → i · g ≋ f → g ≋ p · f
    equalizer-unique f g ig =
      ≋-trans (≋-sym (·-identityˡ g))
        (≋-trans (·-cong (≋-sym pi) ≋-refl)
          (≋-trans (·-assoc p i g) (·-cong {A = p} ≋-refl ig)))

    -- p is the coequalizer of e and I.
    coequalizer-factor : ∀ (h : Matrix n a) → h · e ≋ h → (h · i) · p ≋ h
    coequalizer-factor h he = ≋-trans (·-assoc h i p) he

    coequalizer-unique : ∀ (h : Matrix n a) (g : Matrix n b) → g · p ≋ h → g ≋ h · i
    coequalizer-unique h g gp =
      ≋-sym (≋-trans (·-cong (≋-sym gp) ≋-refl)
        (≋-trans (·-assoc g p i) (≋-trans (·-cong {A = g} ≋-refl pi) (·-identityʳ g))))

-- A map F of matrices that respects ≋, products and identities carries splittings to splittings.
module Preserved {c′ ℓ′} (R′ : Semiring c′ ℓ′) where
  open Matrix.Base R′ using () renaming (Matrix to Matrix′; _·_ to _·′_; I to I′; _≋_ to _≋′_; ≋-sym to ≋′-sym; ≋-trans to ≋′-trans)

  module _ (d : ℕ → ℕ) (F : ∀ {m n} → Matrix m n → Matrix′ (d m) (d n))
    (F-cong : ∀ {m n} {A B : Matrix m n} → A ≋ B → F A ≋′ F B)
    (F-· : ∀ {m k n} (A : Matrix m k) (B : Matrix k n) → F (A · B) ≋′ F A ·′ F B)
    (F-I : ∀ {n} → F (I {n}) ≋′ I′ {d n}) where

    split : ∀ {a b} (i : Matrix a b) (p : Matrix b a) → p · i ≋ I → F p ·′ F i ≋′ I′
    split i p pi = ≋′-trans (≋′-sym (F-· p i)) (≋′-trans (F-cong pi) F-I)
