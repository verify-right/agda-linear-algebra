{-# OPTIONS --safe --without-K #-}
-- Vectors annihilated by H factor through the kernel basis of H.
--
-- If every column of K′ : n × k satisfies H·K′ = 0, then K′ = K·(Coord·K′) where K, Coord are the kernel generators and
-- coordinates of H (`LinearAlgebra.KernelBasis`). In particular, if the constraints of H are a subset of the constraints
-- of H′, the kernel basis K_{H′} of the larger constraint set equals K_H · (Coord_H · K_{H′}): a change of basis matrix
-- between kernel bases (`kernel-factor`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.KernelFactor {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (sym)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (0#)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
import LinearAlgebra.KernelBasis isField inverse nontrivial as KB

module _ {m n k} (H : Matrix m n) (K′ : Matrix n k) where
  kernel-factor : (∀ i l → (H ∙ K′) i l ≡ 0#) → K′ ≈ KB.K H ∙ (KB.Coord H ∙ K′)
  kernel-factor ker j l = sym (KB.generators-span H (λ t → K′ t l) (λ i → ker i l) j)
