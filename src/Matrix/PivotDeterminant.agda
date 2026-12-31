{-# OPTIONS --safe --without-K #-}
-- A matrix with distinct pivots is nonsingular.
--
-- Let L be an n×n matrix over an integral domain and π : Fin n → Fin n
-- injective, with L i (π i) ≠ 0 and L i j = 0 for π i < j: the last nonzero
-- entry of row i is in column π i. Then det L ≠ 0 (`pivot-det`).
-- Proof: π is a bijection (`inverse`, by the pigeonhole principle), so
-- reordering the rows by τ = π⁻¹ gives a lower triangular matrix with
-- nonzero diagonal; det (L ∘ τ) = det P_τ · det L (`det-mul`), and
-- det (L ∘ τ) = ∏ᵢ L (τ i) i ≠ 0.
-- Use: the leading-coefficient matrix of a matrix in weak Popov form
-- (`LinearAlgebra.WeakPopov.Determinant`).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Matrix.PivotDeterminant {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘) (integral : ∀ {a b} → a ≢ 𝟘 → b ≢ 𝟘 → a ⊗ b ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (Fin; _<_; punchOut) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using (any?; _≟_; punchOut-injective; injective⇒≤)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)

R : CommutativeRing _ _
R = record { isCommutativeRing = isRing }
open CommutativeRing R using (Carrier; _*_; 0#; zeroʳ)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix; _·_)
open import Matrix.Selection (CommutativeRing.semiring R) using (rowsAt; select-rows)
open import Matrix.Determinant R using (det; det-cong; det-mul)
open import Matrix.Determinant.Triangular R using (prod; lower)

-- An injective map Fin n → Fin n is surjective.
inverse : ∀ {n} (π : Fin n → Fin n) → (∀ {i j} → π i ≡ π j → i ≡ j) → ∀ j → Σ (Fin n) λ i → π i ≡ j
inverse {suc n} π inj j with any? (λ i → π i ≟ j)
... | yes found = found
... | no missing = Data.Empty.⊥-elim (ℕP.<-irrefl refl (injective⇒≤ {f = f} f-inj))
  where
  import Data.Empty
  avoid : ∀ i → j ≢ π i
  avoid i e = missing (i , sym e)
  f : Fin (suc n) → Fin n
  f i = punchOut (avoid i)
  f-inj : ∀ {i i′} → f i ≡ f i′ → i ≡ i′
  f-inj e = inj (punchOut-injective (avoid _) (avoid _) e)

prod-nonzero : ∀ {n} (f : Fin n → Carrier) → (∀ i → f i ≢ 0#) → prod f ≢ 0#
prod-nonzero {zero} f h = 1≢0
prod-nonzero {suc n} f h = integral (h fzero) (prod-nonzero (λ i → f (fsuc i)) (λ i → h (fsuc i)))

module _ {n} (L : Matrix n n) (π : Fin n → Fin n) (inj : ∀ {i j} → π i ≡ π j → i ≡ j)
  (pivot : ∀ i → L i (π i) ≢ 0#) (right : ∀ i j → π i < j → L i j ≡ 0#) where

  private
    τ : Fin n → Fin n
    τ j = proj₁ (inverse π inj j)

    πτ : ∀ j → π (τ j) ≡ j
    πτ j = proj₂ (inverse π inj j)

    M : Matrix n n
    M i j = L (τ i) j

    triangular : ∀ i j → i < j → M i j ≡ 0#
    triangular i j lt = right (τ i) j (subst (_< j) (sym (πτ i)) lt)

    diagonal : ∀ i → M i i ≢ 0#
    diagonal i = subst (λ k → L (τ i) k ≢ 0#) (πτ i) (pivot (τ i))

  pivot-det : det L ≢ 0#
  pivot-det z = prod-nonzero (λ i → M i i) diagonal (trans (sym (lower M triangular))
    (trans (sym (det-cong (select-rows τ L))) (trans (det-mul (rowsAt τ) L)
      (trans (cong (det (rowsAt τ) *_) z) (zeroʳ _)))))
