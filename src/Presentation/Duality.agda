{-# OPTIONS --safe --without-K #-}
-- Annihilator duality for positive primitive images.
--
-- Let R : m × n, S : s × n and K_R the kernel generators of R. The image of ker R under S,
--     S(ker R) = {z | ∃ x. R x = 0 ∧ S x = z},
-- is the column space of M = S·K_R. Let N = K(Mᵀ) be the kernel generators of Mᵀ. Then
--     z ∈ S(ker R)  ⇔  Nᵀ z = 0.                                   (`pp-image⇒annihilated`, `annihilated⇒pp-image`)
-- So the existential formula has an equivalent system of equations Nᵀ z = 0 ("kernel presentation
-- of the image"). The proof uses `LinearAlgebra.Factorization.alternative` on Mᵀ: either z is
-- a combination of the rows of Mᵀ (z = M F, so x = K_R F is a witness), or a vector v with
-- Mᵀ v = 0 and z·v ≠ 0 exists; but v = N c by `generators-span`, so z·v = (Nᵀ z)·c = 0.
-- Conversely Nᵀ M = (Mᵀ N)ᵀ = 0. The dimension of S(ker R) is rank M = rank [R;S] − rank R
-- (`Presentation.KernelRestriction.rank-stack`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.Duality {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; dot; dot-cong; module Solve; Kernel)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; generators-span)
import Presentation.Image isField inverse nontrivial as Image

module _ {m s n : ℕ} (R : Matrix m n) (S : Matrix s n) where
  private
    KR = K R
    M : Matrix s (Solve.nullity R)
    M = S ∙ KR

  -- The annihilator of S(ker R): the rows of Nᵀ, N = K(Mᵀ).
  annihilator = Image.annihilator M

  pp-image⇒annihilated : ∀ z → (Σ (Row n) λ x → Kernel R x × (∀ i → dot (S i) x ≡ z i)) → Kernel annihilator z
  pp-image⇒annihilated z (x , kR , sz) = Image.colspace⇒annihilated M z (y , λ i → sym (z≡ i))
    where
    y : Row (Solve.nullity R)
    y l = dot (Coord R l) x
    z≡ : ∀ i → z i ≡ dot (M i) y
    z≡ i = trans (sym (sz i)) (trans (dot-cong (S i) (λ j → sym (generators-span R x kR j))) (sym (Product.assoc S KR i y)))

  annihilated⇒pp-image : ∀ z → Kernel annihilator z → Σ (Row n) λ x → Kernel R x × (∀ i → dot (S i) x ≡ z i)
  annihilated⇒pp-image z ann with Image.annihilated⇒colspace M z ann
  ... | F , jy = x , kx , sx
    where
    x : Row n
    x l = dot (KR l) F
    kx : Kernel R x
    kx i = trans (sym (Product.assoc R KR i F)) (Image.dot-zeroRow _ F (kernel-generators R i))
    sx : ∀ i → dot (S i) x ≡ z i
    sx i = trans (sym (Product.assoc S KR i F)) (jy i)
