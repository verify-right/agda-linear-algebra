{-# OPTIONS --safe --without-K #-}
-- The determinant is invariant under simultaneous reindexing of rows and columns.
--
-- For an injective σ : Fin n → Fin n, the permutation matrix Pσ i j = I (σ i) j and its transpose Qσ i j = I i (σ j):
--     Pσ · M · Qσ = M ∘ (σ × σ)   and   Pσ · Qσ = I,
-- the second because σ i = σ j only for i = j. Multiplicativity of the determinant then gives
--     det Pσ · det Qσ = 1   and   det (M ∘ (σ × σ)) = det Pσ · det M · det Qσ = det M      (`det-reindex`).
-- No sign of σ is computed: the two factors cancel. Only injectivity is assumed; on a finite set it implies
-- bijectivity, but the proof never needs the inverse map.
-- A companion for size equalities: casting the index type does not change the determinant (`det-cast`), which lets
-- one compare determinants of matrices whose sizes agree only propositionally, such as the two block orders
-- k + m and m + k.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII, §4 (determinants and permutation matrices).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.DeterminantReindex {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; cast)
open import Data.Fin.Properties using (_≟_; cast-is-id)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; delta-left; delta-right; sum-cong-≋)
open import Matrix.CauchyBinet R using (I-diag; I-off)
open import Matrix.Determinant R using (det; det-cong; det-identity; det-mul)

-- Casting the size leaves the determinant unchanged.
det-cast : ∀ {p q} (eq : p P.≡ q) (M : Matrix q q) → det (λ i j → M (cast eq i) (cast eq j)) ≈ det M
det-cast P.refl M = det-cong (λ i j → reflexive (P.cong₂ M (cast-is-id P.refl i) (cast-is-id P.refl j)))

module _ {n} (σ : Fin n → Fin n) (inj : ∀ {i j} → σ i P.≡ σ j → i P.≡ j) where

  -- The permutation matrix of σ, and the companion Qσ (its transpose, I being symmetric).
  Pσ Qσ : Matrix n n
  Pσ i j = I (σ i) j
  Qσ i j = I i (σ j)

  private
    -- Pσ selects the row σ i; Qσ selects the column σ j.
    rows : ∀ (M : Matrix n n) i t → (Pσ · M) i t ≈ M (σ i) t
    rows M i t = delta-left (σ i) (λ s → M s t)

    both : ∀ (M : Matrix n n) i j → ((Pσ · M) · Qσ) i j ≈ M (σ i) (σ j)
    both M i j = trans (sum-cong-≋ {n} (λ t → *-cong (rows M i t) refl)) (delta-right (σ j) (λ t → M (σ i) t))

    -- Pσ · Qσ = I, by injectivity.
    orthogonal : (Pσ · Qσ) ≋ I
    orthogonal i j = trans (delta-left (σ i) (λ t → I t (σ j))) (go (σ i ≟ σ j))
      where
      go : _ → I (σ i) (σ j) ≈ I i j
      go (yes e) = trans (I-diag′ e) (sym (I-diag′ (inj e)))
        where I-diag′ : ∀ {a b : Fin n} → a P.≡ b → I a b ≈ 1#
              I-diag′ {a} P.refl = I-diag a
      go (no ne) = trans (I-off ne) (sym (I-off (λ e → ne (P.cong σ e))))

    units : det Pσ * det Qσ ≈ 1#
    units = trans (sym (det-mul Pσ Qσ)) (trans (det-cong orthogonal) (det-identity n))

  -- det (M ∘ (σ × σ)) = det M.
  det-reindex : ∀ (M : Matrix n n) → det (λ i j → M (σ i) (σ j)) ≈ det M
  det-reindex M = begin
    det (λ i j → M (σ i) (σ j))        ≈⟨ det-cong (λ i j → sym (both M i j)) ⟩
    det ((Pσ · M) · Qσ)                ≈⟨ det-mul (Pσ · M) Qσ ⟩
    det (Pσ · M) * det Qσ              ≈⟨ *-congʳ (det-mul Pσ M) ⟩
    det Pσ * det M * det Qσ            ≈⟨ shuffle (det Pσ) (det M) (det Qσ) ⟩
    (det Pσ * det Qσ) * det M          ≈⟨ *-congʳ units ⟩
    1# * det M                         ≈⟨ *-identityˡ _ ⟩
    det M                              ∎
    where
    shuffle : ∀ x y z → x * y * z ≈ (x * z) * y
    shuffle x y z = trans (*-assoc x y z) (trans (*-congˡ (*-comm y z)) (sym (*-assoc x z y)))

-- The same for an injective renaming between index types whose sizes are only propositionally equal.
det-rename : ∀ {p q} → p P.≡ q → (σ : Fin p → Fin q) → (∀ {i j} → σ i P.≡ σ j → i P.≡ j) →
  (M : Matrix q q) → det (λ i j → M (σ i) (σ j)) ≈ det M
det-rename P.refl = det-reindex
