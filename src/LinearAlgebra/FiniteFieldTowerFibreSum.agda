{-# OPTIONS --safe --without-K #-}
-- The fibre sum S(p) = Σ_{x ∈ K} #{y ∈ K : y² = p(x)} of `LinearAlgebra.QuadraticFibreSum` over K = F[X]/(g), for p ∈ F[X],
-- as an opaque function of (g, e, J, p). Two sums over the same tower field are compared through g, e, J and p
-- only; the operations of K are not unfolded.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; map)
open import Data.Product.Base using (∃)
open import Data.Integer.Base using (ℤ)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
import LinearAlgebra.FiniteFieldTower as FFT
import LinearAlgebra.QuadraticFibreSum as QF

module LinearAlgebra.FiniteFieldTowerFibreSum {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  where

private module T = FFT.Tower isFieldF inverseF 1≢0F

opaque
  sum : ∀ g e → FFT.Irreducible isFieldF inverseF 1≢0F g e → List (Fin q) → ℤ
  sum g e J p = QF.S (T.isField g e J) (T.inverse g e J) (T.nontrivial g e J) (map (T.embed g e J) p)

  sum-def : ∀ g e J p → sum g e J p ≡ QF.S (T.isField g e J) (T.inverse g e J) (T.nontrivial g e J) (map (T.embed g e J) p)
  sum-def g e J p = refl
