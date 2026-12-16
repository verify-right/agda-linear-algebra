{-# OPTIONS --safe --without-K #-}
-- A triangular matrix whose diagonal entries are units has a right inverse, over a commutative ring.
-- `det-unit-inverse`: det M invertible ⇒ right inverse u·adj M.
-- Proof: det M = ∏ᵢ Mᵢᵢ (`Matrix.Determinant.Triangular.lower`) is a unit with inverse ∏ᵢ vᵢ, and
-- M · (u·adj M) = u·det M · I = I (`Matrix.Adjugate`).  No division and no field are needed.
-- Instances: the reversed Hankel matrix of the multiplicity-code duality (`Arithmetic.HankelAntiTriangular`, unit diagonal 1),
-- and the matrices P_a, N_a of Camps Moreno et al., Lemma 5.5 / Def. 5.9 (anti-triangular, nonzero antidiagonal) after reversal.
open import Algebra.Bundles using (CommutativeRing)
module LinearAlgebra.UnitTriangularInverse {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin; _<_)
import Data.Fin.Properties
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; ∃)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup as CS
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; sum; sum-cong-≋; *-distribˡ-sum)
open import Matrix.Determinant R using (det)
open import Matrix.Determinant.Triangular R using (prod; prod-cong; prod-one; lower)
open import Matrix.Adjugate R using (adj; adjugate-diagonal; adjugate-off)
open import Matrix.CauchyBinet R using (I-diag; I-off)

private
  prod-* : ∀ {n} (f g : Fin n → Carrier) → prod f * prod g ≈ prod (λ i → f i * g i)
  prod-* {zero} f g = *-identityˡ 1#
  prod-* {suc n} f g = trans (CS.medial (f Fin.zero) (prod (λ i → f (Fin.suc i))) (g Fin.zero) (prod (λ i → g (Fin.suc i))))
    (*-cong refl (prod-* (λ i → f (Fin.suc i)) (λ i → g (Fin.suc i))))

-- A square matrix whose determinant has an inverse u has the right inverse u·adj M.
det-unit-inverse : ∀ {n} (M : Matrix n n) (u : Carrier) → det M * u ≈ 1# → ∃ λ B → (M · B) ≋ I
det-unit-inverse {n} M u du = B , inv
  where
  B : Matrix n n
  B i k = u * adj M i k
  scaled : ∀ i k → (M · B) i k ≈ u * (M · adj M) i k
  scaled i k = trans (sum-cong-≋ {n} (λ l → swap-term (M i l) (adj M l k))) (sym (*-distribˡ-sum {n} u (λ l → M i l * adj M l k)))
    where swap-term : ∀ x a → x * (u * a) ≈ u * (x * a)
          swap-term x a = trans (sym (*-assoc x u a)) (trans (*-cong (*-comm x u) refl) (*-assoc u x a))
  by : ∀ i k → Dec (i P.≡ k) → u * (M · adj M) i k ≈ I i k
  by i k (yes P.refl) = trans (*-cong refl (adjugate-diagonal M i)) (trans (*-comm _ _) (trans du (sym (I-diag i))))
  by i k (no ne) = trans (*-cong refl (adjugate-off M i k ne)) (trans (zeroʳ _) (sym (I-off ne)))
  inv : (M · B) ≋ I
  inv i k = trans (scaled i k) (by i k (i Data.Fin.Properties.≟ k))

-- Lower-triangular with invertible diagonal entries ⇒ right inverse.
lower-inverse : ∀ {n} (M : Matrix n n) → (∀ i j → i < j → M i j ≈ 0#) → (∀ i → ∃ λ v → M i i * v ≈ 1#) →
  ∃ λ B → (M · B) ≋ I
lower-inverse {n} M tri units = det-unit-inverse M (prod v) du
  where
  v : Fin n → Carrier
  v i = proj₁ (units i)
  du : det M * prod v ≈ 1#
  du = trans (*-cong (lower M tri) refl) (trans (prod-* (λ i → M i i) v) (prod-one (λ i → proj₂ (units i))))
