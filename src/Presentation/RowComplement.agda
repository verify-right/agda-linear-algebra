{-# OPTIONS --safe --without-K #-}
-- A complement of a kernel, from a rank factorization.
--
-- For A : m × n over a finite field, `LinearAlgebra.RowBasis.Factorization A` gives R : r × n and S : n × r with
-- R S = 1 and A = F R, F injective (nullity 0). Then ker A = ker R (`ker-A⇒R`, `ker-R⇒A`), and every c ∈ Fⁿ splits as
-- c = (c − S R c) + S (R c) with c − S R c ∈ ker A (`split-kernel`); the image of S meets ker A only in 0
-- (`S-injective-mod`). So the r columns of S span a complement of ker A, r = rank A.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.RowComplement {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong; module Solve)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-sym)
open import Presentation.Image isField inverse nontrivial using (dot-zeroVec)
open import LinearAlgebra.RowBasis isField inverse nontrivial using (module Factorization; kernel-trivial)
open import Presentation.Join isField inverse nontrivial using (dot-add-vec)
open import LinearAlgebra.Factorization isField _≟_ inverse using (factor-kernel)
open import LinearAlgebra.DotAlgebra isField inverse nontrivial using (dot-neg)
open CommutativeRing Field using (0#; -_; +-identityʳ; -‿inverseʳ; +-comm; +-assoc; -‿cong)
  renaming (_+_ to _⊞_)

-- Matrix–vector product.
apply : ∀ {a b} → Matrix a b → Row b → Row a
apply M x i = dot (M i) x

module _ {m n} (A : Matrix m n) where
  open Factorization A using (r; R; S; F; right-inverse; factor; nullity-F)

  private
    dot-congˡ : ∀ {k} {u v : Row k} (x : Row k) → (∀ j → u j ≡ v j) → dot u x ≡ dot v x
    dot-congˡ {u = u} {v} x e = trans (dot-sym u x) (trans (dot-cong x e) (dot-sym x v))

  RS : ∀ y c → apply R (apply S y) c ≡ y c
  RS y c = trans (dot-dot (R c) S y) (trans (dot-congˡ y (λ c′ → right-inverse c c′)) (dot-row c y))

  ker-R⇒A : ∀ x → Kernel R x → Kernel A x
  ker-R⇒A x k = factor-kernel R A (F , factor) x k

  ker-A⇒R : ∀ x → Kernel A x → Kernel R x
  ker-A⇒R x k = kernel-trivial F nullity-F (apply R x)
    (λ i → trans (dot-dot (F i) R x) (trans (sym (dot-congˡ x (factor i))) (k i)))

  -- c = (c − S R c) + S R c with c − S R c ∈ ker A.
  part : Row n → Row n
  part c j = c j ⊞ - apply S (apply R c) j

  part+ : ∀ c j → part c j ⊞ apply S (apply R c) j ≡ c j
  part+ c j = trans (+-assoc _ _ _) (trans (cong (c j ⊞_) (trans (+-comm _ _) (-‿inverseʳ _))) (+-identityʳ _))
    where open CommutativeRing Field using (-‿inverseˡ)

  split-kernel : ∀ c → Kernel A (part c)
  split-kernel c = ker-R⇒A (part c) (λ c′ → trans (dot-add-vec (R c′) c _)
    (trans (cong (dot (R c′) c ⊞_) (trans (dot-neg (R c′) _) (-‿cong (RS (apply R c) c′)))) (-‿inverseʳ _)))

  S-injective-mod : ∀ y → Kernel A (apply S y) → ∀ c → y c ≡ 0#
  S-injective-mod y k c = trans (sym (RS y c)) (ker-A⇒R (apply S y) k c)
