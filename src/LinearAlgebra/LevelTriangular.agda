{-# OPTIONS --safe --without-K #-}
-- Block-triangular injectivity. Index the rows and columns of a square matrix M by the same finite set and give each
-- index a level ℓ : Fin n → ℕ. Suppose
--   * M r c = 0 when the level of c exceeds the level of r (block lower-triangular), and
--   * for every level L, the diagonal block (rows and columns of level L) is injective:
--     a vector supported on level L whose image vanishes on the rows of level L is zero.
-- Then M is injective: M v = 0 implies v = 0.
-- Proof: strong induction on the level. If v vanishes below level L, then on the rows of level L the vector
-- v and its restriction to level L have the same image (levels below contribute 0 since v = 0 there, levels above
-- since M = 0 there), so the restriction vanishes by injectivity of the diagonal block.
-- Used for matrices whose diagonal blocks are invertible by a separate argument (e.g. Vandermonde blocks).
open import Algebra.Bundles using (CommutativeRing)
module LinearAlgebra.LevelTriangular {c ℓr} (R : CommutativeRing c ℓr) where

open import Level using (_⊔_)
open CommutativeRing R using (Carrier; _≈_; _*_; 0#; refl; sym; trans; semiring; zeroʳ; zeroˡ) renaming (*-cong to *-cong)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Function.Base using (case_of_; _|>_)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
import Relation.Binary.PropositionalEquality as ≡

module _ {n : ℕ} (M : Matrix n n) (level : Fin n → ℕ) where

  Triangular : Set ℓr
  Triangular = ∀ r q → level r < level q → M r q ≈ 0#

  -- Injectivity of the diagonal block at level L.
  DiagonalInjective : ℕ → Set (c ⊔ ℓr)
  DiagonalInjective L = ∀ (w : Fin n → Carrier) → (∀ q → level q ≡.≢ L → w q ≈ 0#) →
    (∀ r → level r ≡.≡ L → sum (λ q → M r q * w q) ≈ 0#) → ∀ q → w q ≈ 0#

  -- Restriction of v to level L.
  keep : ∀ {P : Set} → Dec P → Carrier → Carrier
  keep (yes _) x = x
  keep (no _) x = 0#

  restrict : ℕ → (Fin n → Carrier) → Fin n → Carrier
  restrict L v p = keep (level p NP.≟ L) (v p)

  restrict-at : ∀ L v p → level p ≡.≡ L → restrict L v p ≈ v p
  restrict-at L v p e = go (level p NP.≟ L)
    where
    go : (d : Dec (level p ≡.≡ L)) → keep d (v p) ≈ v p
    go (yes _) = refl
    go (no ne) = ⊥-elim (ne e)

  restrict-off : ∀ L v p → level p ≡.≢ L → restrict L v p ≈ 0#
  restrict-off L v p ne = go (level p NP.≟ L)
    where
    go : (d : Dec (level p ≡.≡ L)) → keep d (v p) ≈ 0#
    go (yes e) = ⊥-elim (ne e)
    go (no _) = refl

  -- If M v vanishes on the rows of level below N, then v vanishes on the columns of level below N.
  -- Only the diagonal blocks of levels below N are used.
  level-injective-below : ∀ N → Triangular → (∀ L → L < N → DiagonalInjective L) →
    ∀ (v : Fin n → Carrier) → (∀ r → level r < N → sum (λ q → M r q * v q) ≈ 0#) → ∀ q → level q < N → v q ≈ 0#
  level-injective-below N tri diag v Mv q lq = below (suc (level q)) (lq) q (NP.n<1+n _)
    where
    step : ∀ L → L < N → (∀ p → level p < L → v p ≈ 0#) → ∀ p → level p < suc L → v p ≈ 0#
    step L L<N ih p lt with NP.<-cmp (level p) L
    ... | tri< a _ _ = ih p a
    ... | tri≈ _ eq _ = trans (sym (restrict-at L v p eq)) (diag L L<N w (restrict-off L v) w-image p)
      where
      w = restrict L v
      termwise : ∀ r → level r ≡.≡ L → ∀ p′ → M r p′ * w p′ ≈ M r p′ * v p′
      termwise r lr p′ with NP.<-cmp (level p′) L
      ... | tri< a _ _ = trans (*-cong refl (restrict-off L v p′ (NP.<⇒≢ a))) (trans (zeroʳ _) (sym (trans (*-cong refl (ih p′ a)) (zeroʳ _))))
      ... | tri≈ _ e _ = *-cong refl (restrict-at L v p′ e)
      ... | tri> _ _ b = trans (*-cong (tri r p′ (≡.subst (_< level p′) (≡.sym lr) b)) refl) (trans (zeroˡ _) (sym (trans (*-cong (tri r p′ (≡.subst (_< level p′) (≡.sym lr) b)) refl) (zeroˡ _))))
      w-image : ∀ r → level r ≡.≡ L → sum (λ p′ → M r p′ * w p′) ≈ 0#
      w-image r lr = trans (sum-cong-≋ (termwise r lr)) (Mv r (≡.subst (_< N) (≡.sym lr) L<N))
    ... | tri> _ _ b = ⊥-elim (NP.≤⇒≯ (NP.≤-pred lt) b)

    below : ∀ L → L ≤ N → ∀ p → level p < L → v p ≈ 0#
    below zero _ p ()
    below (suc L) le = step L le (below L (NP.<⇒≤ le))

  level-injective : Triangular → (∀ L → DiagonalInjective L) →
    ∀ (v : Fin n → Carrier) → (∀ r → sum (λ q → M r q * v q) ≈ 0#) → ∀ q → v q ≈ 0#
  level-injective tri diag v Mv q = level-injective-below (suc (level q)) tri (λ L _ → diag L) v (λ r _ → Mv r) q (NP.n<1+n _)
