{-# OPTIONS --safe --without-K #-}
-- Discriminant of a finite free commutative algebra and change of basis.
--
-- The discriminant of the basis e = (e₁ … eₙ) is disc e = det (Tr(eᵢ eⱼ)).
-- If f_j = Σᵢ Pᵢⱼ eᵢ is another family, then
--   (Tr(f_j f_l)) = Pᵀ G P   (`gram-change`)  and
--   disc f = det(P)² · disc e                  (`disc-change`),
-- so the discriminant of a basis is determined up to the square of a unit,
-- and an index-m sublattice has discriminant m² · disc. Only the
-- multiplicativity and transpose-invariance of `det` and the bilinearity
-- of the trace form (`Algebra.FiniteFree.TraceForm`) are used; P need not
-- be invertible.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter VI, §5 (discriminant of a finite free algebra over a basis);
--   the identity is the transformation law Pᵀ G P of a bilinear form.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.FiniteFree.Discriminant {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; sum; sum-cong-≋; ∑-comm; *-distribʳ-sum)
open import Matrix.Determinant R using (det; det-mul; det-cong)
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Algebra.FiniteFree R
open import Algebra.FiniteFree.TraceForm R

module _ {n : ℕ} (T : Table n) where

  -- New family: the j-th column of P.
  family : Matrix n n → Fin n → El n
  family P j i = P i j

  disc : Carrier
  disc = det (gram T)

  gram-of : Matrix n n → Matrix n n
  gram-of P j l = trace′ T (_⊙_ T (family P j) (family P l))

  gram-change : (P : Matrix n n) → ∀ j l →
    gram-of P j l ≈ (((λ a b → P b a) · gram T) · P) j l
  gram-change P j l = begin
    trace′ T (_⊙_ T (family P j) (family P l))
      ≈⟨ trace-form T (family P j) (family P l) ⟩
    sum {n} (λ i → sum {n} (λ k → P i j * gram T i k * P k l))
      ≈⟨ ∑-comm {n} {n} (λ i k → P i j * gram T i k * P k l) ⟩
    sum {n} (λ k → sum {n} (λ i → P i j * gram T i k * P k l))
      ≈⟨ sum-cong-≋ {n} (λ k → sym (*-distribʳ-sum {n} (P k l) (λ i → P i j * gram T i k))) ⟩
    (((λ a b → P b a) · gram T) · P) j l ∎

  disc-change : (P : Matrix n n) → det (gram-of P) ≈ det P * det P * disc
  disc-change P = begin
    det (gram-of P)
      ≈⟨ det-cong (gram-change P) ⟩
    det (((λ a b → P b a) · gram T) · P)
      ≈⟨ det-mul _ P ⟩
    det ((λ a b → P b a) · gram T) * det P
      ≈⟨ *-congʳ (det-mul (λ a b → P b a) (gram T)) ⟩
    det (λ a b → P b a) * disc * det P
      ≈⟨ *-congʳ (*-congʳ (det-transpose P)) ⟩
    det P * disc * det P
      ≈⟨ solve 3 (λ p d q → p :* d :* q := p :* q :* d) refl (det P) disc (det P) ⟩
    det P * det P * disc ∎
    where open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)
