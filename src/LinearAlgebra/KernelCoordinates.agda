{-# OPTIONS --safe --without-K #-}
-- Matrices whose rows lie in a kernel, in kernel coordinates.
--
-- For H : m × n let K (n × ν) and Coord (ν × n) be the kernel generators and coordinates of
-- `LinearAlgebra.KernelBasis`. Rows y ∈ 𝔽^ν lift to kernel vectors K·y (`lift`) and kernel vectors go back by
-- Coord (`coords`). The two maps are mutually inverse on matrices whose rows lie in ker H (`coords-lift`,
-- `lift-coords`), `lift` lands in ker H (`lift-kernel`), and lifting preserves rank (`lift-rank`). So r × n
-- matrices of rank R with rows in ker H correspond to r × ν matrices of rank R, ν = nullity H. This is the
-- change of basis behind the count of square-zero matrices (δ = B·C with C·B = 0).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.KernelCoordinates {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; Kernel; module Solve)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ; Id; dot-row; dot-sym; rank-transpose)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import LinearAlgebra.RankPreimage isField inverse nontrivial using (rank-same-kernel)
import LinearAlgebra.KernelBasis isField inverse nontrivial as KB
open CommutativeRing Field using (0#; zeroʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to sum-zero)

private
  dot-zeroʳ : ∀ {n} (r x : Row n) → (∀ i → x i ≡ 0#) → dot r x ≡ 0#
  dot-zeroʳ {n} r x z = trans (sum-cong-≋ {n} (λ i → trans (cong (CommutativeRing._*_ Field (r i)) (z i)) (zeroʳ (r i)))) (sum-zero n)

  dot-zeroˡ : ∀ {n} (r x : Row n) → (∀ i → r i ≡ 0#) → dot r x ≡ 0#
  dot-zeroˡ r x z = trans (dot-sym r x) (dot-zeroʳ x r z)

module _ {m n} (H : Matrix m n) where
  private
    K = KB.K H
    Coord = KB.Coord H
    ν = Solve.nullity H

  lift : ∀ {r} → Matrix r ν → Matrix r n
  lift Y i j = dot (K j) (Y i)

  coords : ∀ {r} → Matrix r n → Matrix r ν
  coords C i k = dot (Coord k) (C i)

  -- Coord · K = I.
  coords-lift : ∀ {r} (Y : Matrix r ν) → ∀ i k → coords (lift Y) i k ≡ Y i k
  coords-lift Y i k = trans (dot-dot (Coord k) K (Y i))
    (trans (trans (dot-sym _ (Y i)) (trans (dot-cong (Y i) (λ t → KB.coordinates-of-generators H k t)) (dot-sym (Y i) _)))
           (dot-row k (Y i)))

  -- K · Coord is the identity on ker H.
  lift-coords : ∀ {r} (C : Matrix r n) → (∀ i → Kernel H (C i)) → ∀ i j → lift (coords C) i j ≡ C i j
  lift-coords C ker i j = KB.generators-span H (C i) (ker i) j

  -- H · K = 0.
  lift-kernel : ∀ {r} (Y : Matrix r ν) → ∀ i → Kernel H (lift Y i)
  lift-kernel Y i a = trans (dot-dot (H a) K (Y i)) (dot-zeroˡ _ (Y i) (λ t → KB.kernel-generators H a t))

  -- Lifting preserves rank: K is injective.
  lift-rank : ∀ {r} (Y : Matrix r ν) → Solve.rank (lift Y) ≡ Solve.rank Y
  lift-rank Y = trans (sym (rank-transpose (lift Y))) (trans (rank-same-kernel (lift Y ᵀ) (Y ᵀ) to from) (rank-transpose Y))
    where
    z : Row _ → Row ν
    z x k = dot (λ i → Y i k) x
    entry : ∀ x j → dot ((lift Y ᵀ) j) x ≡ dot (K j) (z x)
    entry x j = sym (dot-dot (K j) (λ k i → Y i k) x)
    Zm : Row ν → Matrix 1 ν
    Zm w _ = w
    to : ∀ x → Kernel (lift Y ᵀ) x → Kernel (Y ᵀ) x
    to x kx t = trans (sym (coords-lift (Zm (z x)) zero t))
      (dot-zeroʳ (Coord t) _ (λ j → trans (sym (entry x j)) (kx j)))
    from : ∀ x → Kernel (Y ᵀ) x → Kernel (lift Y ᵀ) x
    from x kx j = trans (entry x j) (dot-zeroʳ (K j) (z x) kx)
