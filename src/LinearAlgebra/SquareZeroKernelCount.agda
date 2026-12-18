{-# OPTIONS --safe --without-K #-}
-- For a square-zero M × M matrix X of rank L, the number of nonzero vectors in ker X is q^{M−L} − 1; for any other X it
-- is counted as zero by Q. Precisely, with c X = Σ_{v ≠ 0} [Q L X v]:
--   c X = [X·X = 0 ∧ rank X = L] · (q^{M−L} − 1)          (`nonzero-kernel-count`).
-- Used with the incidence bound for the random-kernel estimate (atg_11 §6).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SquareZeroKernelCount {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using (lookup; replicate)
open import Data.Vec.Properties using (lookup-replicate)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Nullary.Product using (_×-dec_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Empty using (⊥-elim)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; Kernel; dot; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (V; space; Σ[_]; module Product)
open import LinearAlgebra.KernelCount isField inverse using (kernel?)
open import LinearAlgebra.MatrixVec isField inverse nontrivial using (Mat; mat)
open import LinearAlgebra.SquareZero isField inverse nontrivial using (SZ; SZ?; Q; Q?)
open import LinearAlgebra.NonzeroVectors isField inverse nontrivial using (Vs; Z; zeroV; total-nonzero)
open import Counting.Finite using (indicator)
open import Probability.FixedWeight using (total)
open import Probability.ListTotals using (total-scale)
open CommutativeRing Field using (0#; zeroʳ)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to sum-zero)

private
  ind-× : ∀ {A B : Set} (a : Dec A) (b : Dec B) → indicator (does (a ×-dec b)) ≡ indicator (does a) * indicator (does b)
  ind-× (yes _) (yes _) = refl
  ind-× (yes _) (no _) = refl
  ind-× (no _) b = refl

  ind-true : ∀ {A : Set} (d : Dec A) → A → indicator (does d) ≡ 1
  ind-true (yes _) _ = refl
  ind-true (no ¬a) a = ⊥-elim (¬a a)

  kernel-zero : ∀ {M} (H : Matrix M M) → Kernel H (lookup (zeroV M))
  kernel-zero {M} H i = trans (sum-cong-≋ {M} (λ j → trans (cong (CommutativeRing._*_ Field (H i j)) (lookup-replicate j 0#)) (zeroʳ (H i j)))) (sum-zero M)

module _ {M} (L : ℕ) (X : Mat M) where

  private
    a = indicator (does (SZ? L X))
    cX = total (λ v → indicator (does (Q? L X v))) (Z M)

    kernel-total : total (λ v → indicator (does (kernel? (mat X) (lookup v)))) (Vs M) ≡ q ^ Solve.nullity (mat X)
    kernel-total = Product.kernel-count {M} {M} {0} (mat X) (λ _ ()) (mat X)

    Q-total : total (λ v → indicator (does (Q? L X v))) (Vs M) ≡ a * q ^ Solve.nullity (mat X)
    Q-total = trans (Probability.FixedWeight.total-cong (λ v → ind-× (SZ? L X) (kernel? (mat X) (lookup v))) (Vs M))
      (trans (total-scale a _ (Vs M)) (cong (a *_) kernel-total))

    g0 : indicator (does (Q? L X (zeroV M))) ≡ a
    g0 = trans (ind-× (SZ? L X) (kernel? (mat X) (lookup (zeroV M)))) (trans (cong (a *_) (ind-true (kernel? (mat X) (lookup (zeroV M))) (kernel-zero (mat X)))) (NP.*-identityʳ a))

    balance : a * q ^ Solve.nullity (mat X) ≡ a + cX
    balance = trans (sym Q-total) (trans (total-nonzero M (λ v → indicator (does (Q? L X v)))) (cong (λ t → t + cX) g0))

    finish : ∀ (d : Dec (SZ L X)) c → indicator (does d) * q ^ Solve.nullity (mat X) ≡ indicator (does d) + c →
      c ≡ indicator (does d) * (q ^ (M ∸ L) ∸ 1)
    finish (no _) c e = sym e
    finish (yes (_ , rk)) c e = trans (sym (NP.m+n∸m≡n 1 c)) (trans (cong (_∸ 1) (trans (sym e) (trans (NP.*-identityˡ _) (cong (q ^_) nu)))) (sym (NP.+-identityʳ _)))
      where
      nu : Solve.nullity (mat X) ≡ M ∸ L
      nu = trans (sym (NP.m+n∸m≡n L _)) (cong (_∸ L) (trans (cong (_+ _) (sym rk)) (Solve.rank-nullity (mat X))))

  nonzero-kernel-count : total (λ v → indicator (does (Q? L X v))) (Z M) ≡ a * (q ^ (M ∸ L) ∸ 1)
  nonzero-kernel-count = finish (SZ? L X) cX balance
