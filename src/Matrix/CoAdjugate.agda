{-# OPTIONS --safe --without-K #-}
-- An integral left inverse scaled by the minor of selected rows.
--
-- For a square matrix M over a commutative ring, the transposed adjugate
--   coadj M = (adj Mᵀ)ᵀ
-- satisfies coadj M · M = det M ⋆ I with no cancellation hypothesis.  Transposing the right identity
-- Mᵀ · adj Mᵀ = det Mᵀ ⋆ I gives it, and det Mᵀ = det M.  (`Matrix.GramProjector.left-adjugate` proves
-- adj M · M = det M ⋆ I and needs det M cancellable, because it identifies coadj M with adj M.)
--
-- For A : n × d and a row selection J : Fin d → Fin n, put M = A restricted to the rows J and
--   L = coadj M · rowsAt J        (d × n).
-- Then L · A = det M ⋆ I (`selected-left-inverse`).  When det M is a unit, det M⁻¹ ⋆ L is a left inverse
-- of A over the ring; when det M is invertible only after localization, L is the inverse up to that scalar.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. XIII, §4, Prop. 4.16 (adjoint matrix).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.CoAdjugate {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Matrix.Base semiring
open import Matrix.Determinant R using (det)
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Matrix.Adjugate R using (adj)
open import Matrix.GramProjector R using (_⋆_; ⋆-cong; ⋆I-ᵀ; ᵀ-·; adjugate-identity)
import Matrix.Selection semiring as Sel

private variable n d : ℕ

coadj : Matrix d d → Matrix d d
coadj M = (adj (M ᵀ)) ᵀ

left-coadjugate : (M : Matrix d d) → coadj M · M ≋ det M ⋆ I
left-coadjugate M =
  ≋-trans (≋-sym (ᵀ-· M′ (adj M′))) (≋-trans (λ i j → adjugate-identity M′ j i)
    (≋-trans (⋆I-ᵀ (det M′)) (⋆-cong (det-transpose M) ≋-refl)))
  where M′ = M ᵀ

-- The d × d matrix of the rows J of A.
rows : (A : Matrix n d) (J : Fin d → Fin n) → Matrix d d
rows A J i j = A (J i) j

selected-left-inverse : (A : Matrix n d) (J : Fin d → Fin n) →
  (coadj (rows A J) · Sel.rowsAt J) · A ≋ det (rows A J) ⋆ I
selected-left-inverse A J =
  ≋-trans (·-assoc (coadj M) (Sel.rowsAt J) A)
    (≋-trans (·-cong {A = coadj M} ≋-refl (Sel.select-rows J A)) (left-coadjugate M))
  where M = rows A J
