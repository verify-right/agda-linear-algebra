{-# OPTIONS --safe --without-K #-}
-- Cramer's rule for row combinations over a commutative ring.
--
-- Let S be square with det S · u = 1.
--   * `left-inverse`: a right inverse B of S (S·B = I) is also a left inverse (B·S = I).
--     Proof: det B · det S = 1 by `det-mul`, so B has a right inverse B′
--     (`LinearAlgebra.UnitTriangularInverse.det-unit-inverse`), and
--     S = S·(B·B′) = (S·B)·B′ = B′, hence B·S = B·B′ = I.
--   * `row-combination`: the row v of any length-n row vector equals Σᵢ xᵢ·Sᵢ for
--     xᵢ = u·det(S with row i replaced by v). The numerator is a determinant, so
--     bounds on minors bound the coefficients (`Matrix.MinorInterpolation`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter XIII, §4, Proposition 4.16
--   (Cramer's rule via the adjugate), written without division.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.RowCramer {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Vec.Base using (tabulate; _[_]≔_)
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as CS
open import Matrix.Base semiring using
  (Matrix; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; I; sum; sum-cong-≋; ·-assoc; ·-cong; ·-identityˡ; ·-identityʳ; *-distribˡ-sum)
open import Matrix.Determinant R using (det; det-mul; det-identity; det-cong; D)
open import Matrix.Adjugate R using (adj; row-linear; unit)
open import LinearAlgebra.UnitTriangularInverse R using (det-unit-inverse)
open import Relation.Binary.Reasoning.Setoid setoid

left-inverse : ∀ {n} (S B : Matrix n n) {u} → det S * u ≈ 1# → (S · B) ≋ I → (B · S) ≋ I
left-inverse {n} S B {u} du SB = ≋-trans (·-cong ≋-refl S≋B′) (proj₂ (det-unit-inverse B (det S) dB))
  where
  dB : det B * det S ≈ 1#
  dB = trans (*-comm _ _) (trans (sym (det-mul S B)) (trans (det-cong SB) (det-identity n)))
  B′ : Matrix n n
  B′ = proj₁ (det-unit-inverse B (det S) dB)
  BB′ : (B · B′) ≋ I
  BB′ = proj₂ (det-unit-inverse B (det S) dB)
  S≋B′ : S ≋ B′
  S≋B′ = ≋-trans (≋-sym (·-identityʳ S)) (≋-trans (·-cong ≋-refl (≋-sym BB′))
    (≋-trans (≋-sym (·-assoc S B B′)) (≋-trans (·-cong SB ≋-refl) (·-identityˡ B′))))

-- The coefficients of v in the rows of S.
coefficient : ∀ {n} (S : Matrix n n) (u : Carrier) (v : Fin n → Carrier) (i : Fin n) → Carrier
coefficient S u v i = u * D (tabulate S [ i ]≔ v)

row-combination : ∀ {n} (S : Matrix n n) {u} → det S * u ≈ 1# → (v : Fin n → Carrier) (c : Fin n) →
  sum {n} (λ i → coefficient S u v i * S i c) ≈ v c
row-combination {n} S {u} du v c = trans (sum-cong-≋ {n} (λ i → *-congʳ (coef≈ i))) via-matrices
  where
  B : Matrix n n
  B j i = u * adj S j i
  SB : (S · B) ≋ I
  SB = proj₂ (det-unit-inverse S u du)
  BS : (B · S) ≋ I
  BS = left-inverse S B du SB
  V : Matrix 1 n
  V _ j = v j
  swap : ∀ a b → a * (u * b) ≈ u * (a * b)
  swap a b = trans (sym (*-assoc a u b)) (trans (*-cong (*-comm a u) refl) (*-assoc u a b))
  coef≈ : ∀ i → coefficient S u v i ≈ sum {n} (λ j → v j * B j i)
  coef≈ i = trans (*-cong refl (row-linear (tabulate S) i v))
    (trans (*-distribˡ-sum {n} u (λ j → v j * adj S j i)) (sum-cong-≋ {n} (λ j → sym (swap (v j) (adj S j i)))))
  chain : ((V · B) · S) ≋ V
  chain = ≋-trans (·-assoc V B S) (≋-trans (·-cong ≋-refl BS) (·-identityʳ V))
  via-matrices : sum {n} (λ i → sum {n} (λ j → v j * B j i) * S i c) ≈ v c
  via-matrices = chain Fin.zero c
