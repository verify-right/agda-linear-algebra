{-# OPTIONS --safe --without-K #-}
-- Image–kernel duality: the column space of J : k × l equals the kernel of the annihilator Nᵀ,
-- where N = K(Jᵀ) are the kernel generators of Jᵀ:
--     z ∈ {J y} ⇔ Nᵀ z = 0.                              (`colspace⇒annihilated`, `annihilated⇒colspace`)
-- Proof: `Factorization.alternative` on Jᵀ and z: either z is a combination of rows of Jᵀ (z = J F),
-- or some v has Jᵀ v = 0, z·v ≠ 0; but v = N c by `generators-span`, so z·v = (Nᵀ z)·c = 0.
-- Conversely Nᵀ J = (Jᵀ N)ᵀ = 0. Used for the join in the kernel-presented subspace lattice and for
-- `Presentation.Duality`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.Image {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using ()
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; module Solve; Kernel; _≐_)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; dot-sym)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K; Coord; kernel-generators; generators-span; coordinates-of-generators)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (rank-transpose; rank-cong; rank-identity; rank≤columns; Id)
open import LinearAlgebra.RankMono isField inverse nontrivial using (rank-product)
open import Data.Nat.Properties using (≤-antisym; ≤-trans; ≤-reflexive; +-cancelˡ-≡; +-comm)
open import LinearAlgebra.Factorization isField _≟_ inverse using (alternative; comb)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to zeros)
open CommutativeRing Field using (0#; zeroˡ) renaming (_*_ to _⋆_)

dot-zeroRow : ∀ {n} (r y : Row n) → (∀ j → r j ≡ 0#) → dot r y ≡ 0#
dot-zeroRow {n} r y z = trans (sum-cong-≋ {n} (λ j → trans (cong (_⋆ y j) (z j)) (zeroˡ _))) (zeros n)

-- A row dotted with the zero vector.
dot-zeroVec : ∀ {n} (r : Row n) → dot r (λ _ → 0#) ≡ 0#
dot-zeroVec {n} r = trans (sum-cong-≋ {n} (λ j → CommutativeRing.zeroʳ Field (r j))) (zeros n)

module _ {k l : ℕ} (J : Matrix k l) where
  private
    JT = J ᵀ
    N = K JT

  -- Rows of Nᵀ.
  annihilator : Matrix (Solve.nullity JT) k
  annihilator = N ᵀ

  colspace⇒annihilated : ∀ z → (Σ (Row l) λ y → ∀ i → dot (J i) y ≡ z i) → Kernel annihilator z
  colspace⇒annihilated z (y , jy) k′ = trans (dot-cong colN (λ i → sym (jy i))) (trans (dot-dot colN J y) (dot-zeroRow _ y zero-entry))
    where
    colN : Row k
    colN i = N i k′
    zero-entry : ∀ j → dot colN (λ i → J i j) ≡ 0#
    zero-entry j = trans (dot-sym colN (λ i → J i j)) (kernel-generators JT j k′)

  annihilated⇒colspace : ∀ z → Kernel annihilator z → Σ (Row l) λ y → ∀ i → dot (J i) y ≡ z i
  annihilated⇒colspace z ann with alternative JT z
  ... | inj₁ (F , eq) = F , λ i → trans (dot-sym (J i) F) (sym (eq i))
  ... | inj₂ (v , kv , sep) = ⊥-elim (sep zv)
    where
    c : Row _
    c i = dot (Coord JT i) v
    gs : ∀ j → dot (N j) c ≡ v j
    gs = generators-span JT v kv
    zv : dot z v ≡ 0#
    zv = trans (dot-cong z (λ j → sym (gs j))) (trans (dot-dot z N c) (dot-zeroRow _ c (λ k′ → trans (dot-sym z (λ j → N j k′)) (ann k′))))


  -- The annihilator presents a subspace of dimension rank J.
  nullity-annihilator : Solve.nullity annihilator ≡ Solve.rank J
  nullity-annihilator = +-cancelˡ-≡ κ _ _ (trans eqA′ (trans (sym eqB′) (+-comm (Solve.rank J) κ)))
    where
    κ = Solve.nullity JT
    lower : κ ℕ.≤ Solve.rank N
    lower = ≤-trans (≤-reflexive (sym (rank-identity κ)))
              (≤-trans (≤-reflexive (rank-cong (λ i j → sym (coordinates-of-generators JT i j))))
                       (rank-product (Coord JT) N))
    rkN : Solve.rank N ≡ κ
    rkN = ≤-antisym (rank≤columns N) lower
    eqA′ : κ ℕ.+ Solve.nullity annihilator ≡ k
    eqA′ = trans (cong (ℕ._+ Solve.nullity annihilator) (sym (trans (rank-transpose N) rkN))) (Solve.rank-nullity annihilator)
    eqB′ : Solve.rank J ℕ.+ κ ≡ k
    eqB′ = trans (cong (ℕ._+ κ) (sym (rank-transpose J))) (Solve.rank-nullity JT)
