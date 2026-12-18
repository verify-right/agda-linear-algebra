{-# OPTIONS --safe --without-K #-}
-- Random-kernel bound for square-zero matrices (atg_11 §6), in counting form.
--
-- Let S be the square-zero M × M matrices of rank L over 𝔽_q (M = m + 1), Bd a set of nonzero vectors (for example
-- those of Hamming weight ≤ t), and call X ∈ S bad if some v ∈ Bd satisfies X·v = 0. Then
--   #bad · (q^M − 1) ≤ |Bd| · (q^{M−L} − 1) · #S                                        (`random-kernel-bound`),
-- i.e. for X uniform on S: Pr[X is bad] ≤ |Bd| (q^{M−L} − 1) / (q^M − 1). With M = 2L + H, q^{M−L} = q^{L+H}.
-- Proof: every nonzero v kills the same number of members of S (`SquareZeroSymmetry.count-nonzero`, conjugation
-- invariance and transitivity of GL on nonzero vectors), every X ∈ S kills q^{M−L} − 1 nonzero vectors
-- (`SquareZeroKernelCount`), and `Probability.ConstantFibreUnionBound.incidence-bound` is the union bound.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SquareZeroKernelBound {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _^_; _≤_)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; not)
open import Data.List.Base using (List; []; _∷_; filterᵇ; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Vec.Base using (lookup; replicate; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-cong; tabulate∘lookup; lookup-replicate)
open import Data.Fin.Base as Fin using (zero)
open import Relation.Nullary.Decidable using (dec-true)
open import Data.Fin.Properties using (_≟_; all?; ¬∀⇒∃¬)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (does; yes; no; Dec)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (V; space)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.MatrixVec isField inverse nontrivial using (Mat)
open import LinearAlgebra.SquareZero isField inverse nontrivial using (SZ?; Q?)
open import LinearAlgebra.SquareZeroSymmetry isField inverse nontrivial using (count-nonzero)
open import LinearAlgebra.SquareZeroKernelCount isField inverse nontrivial using (nonzero-kernel-count)
open import LinearAlgebra.NonzeroVectors isField inverse nontrivial using (Vs; Z; zeroV; isZero)
open import Counting.Finite using (indicator)
open import Probability.FixedWeight using (total; total-cong)
open import Probability.ListTotals using (total-scale)
open import Probability.ConstantFibreUnionBound using (incidence-bound)
import Probability.Finite as PF
open CommutativeRing Field using (0#; 1#)

Nz : ∀ {M} → V M → Set
Nz {M} v = ∃ λ i → lookup v i ≢ 0#

private

  all-filter : ∀ {A : Set} {P : A → Set} (p : A → Bool) (xs : List A) → (∀ x → p x ≡ true → P x) → All P (filterᵇ p xs)
  all-filter p [] h = []
  all-filter p (x ∷ xs) h with p x in eq
  ... | true = h x eq ∷ all-filter p xs h
  ... | false = all-filter p xs h

  all-sub : ∀ {A : Set} {P : A → Set} (p : A → Bool) {xs : List A} → All P xs → All P (filterᵇ p xs)
  all-sub p [] = []
  all-sub p {x ∷ xs} (px ∷ ps) with p x
  ... | true = px ∷ all-sub p ps
  ... | false = all-sub p ps

  -- A vector with isZero false has a nonzero coordinate.
  nz-coord : ∀ {M} (v : V M) → isZero M v ≡ false → Nz v
  nz-coord {M} v z with all? (λ i → lookup v i ≟ 0#)
  ... | no ¬all = ¬∀⇒∃¬ M (λ i → lookup v i ≡ 0#) (λ i → lookup v i ≟ 0#) ¬all
  ... | yes allz = ⊥-elim (bool-clash (trans (sym (dec-true (PF.Finite._≟_ (space M) (zeroV M) v) eqv)) z))
    where
    eqv : zeroV M ≡ v
    eqv = trans (sym (tabulate∘lookup (zeroV M))) (trans (tabulate-cong (λ i → trans (lookup-replicate i 0#) (sym (allz i)))) (tabulate∘lookup v))
    bool-clash : true ≡ false → ⊥
    bool-clash ()

  Z-nz : ∀ M → All Nz (Z M)
  Z-nz M = all-filter (λ v → not (isZero M v)) (Vs M) (λ v e → nz-coord v (not-true e))
    where
    not-true : ∀ {b} → not b ≡ true → b ≡ false
    not-true {false} e = refl

  Id-diag : ∀ {n} (k : Fin n) → Id n k k ≡ 1#
  Id-diag k with k ≟ k
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  ind≤ : ∀ n → indicator (does (0 NP.<? n)) ≤ n
  ind≤ zero = NP.≤-refl
  ind≤ (suc n) = Data.Nat.Base.s≤s Data.Nat.Base.z≤n

-- Public data of the bound: all M × M matrices, the square-zero rank-L ones, and the bad ones.
Mats : ∀ m → List (Mat (suc m))
Mats m = PF.Finite.elements (PF.vectors≡ (space (suc m)) (suc m))

-- #S = number of square-zero matrices of rank L.
sizeS : ℕ → ℕ → ℕ
sizeS m L = total (λ X → indicator (does (SZ? L X))) (Mats m)

-- κ = q^{M−L} − 1.
kappa : ℕ → ℕ → ℕ
kappa m L = q ^ (suc m ∸ L) ∸ 1

-- #bad: the members of S with a kernel vector in {v : pred v}.
badCount : ∀ m L → (V (suc m) → Bool) → ℕ
badCount m L pred = total (λ X → indicator (does (0 NP.<? total (λ v → indicator (does (Q? L X v))) (filterᵇ pred (Vs (suc m)))))) (Mats m)

module _ (m L : ℕ) (pred : V (suc m) → Bool) (pred-nz : ∀ v → pred v ≡ true → Nz v) where
  private
    M = suc m
    Xs = Mats m
    Bd = filterᵇ pred (Vs M)
    k : Mat M → V M → ℕ
    k X v = indicator (does (Q? L X v))
    e0 : V M
    e0 = tabulate (λ j → Id M j zero)
    e0nz : lookup e0 zero ≢ 0#
    e0nz e = nontrivial (trans (sym (Id-diag {M} zero)) (trans (sym (lookup∘tabulate (λ j → Id M j zero) zero)) e))
    P = total (λ X → k X e0) Xs
    κ = kappa m L
    S = sizeS m L
    bad : Mat M → ℕ
    bad X = indicator (does (0 NP.<? total (k X) Bd))

  random-kernel-bound : badCount m L pred * length (Z (suc m)) ≤ length (filterᵇ pred (Vs (suc m))) * (kappa m L * sizeS m L)
  random-kernel-bound = NP.≤-trans
    (incidence-bound Xs k Nz P hP (Z M) Bd (λ X → κ * indicator (does (SZ? L X))) bad (Z-nz M) (all-filter pred (Vs M) pred-nz) hc hb)
    (NP.≤-reflexive (cong (length Bd *_) (total-scale κ (λ X → indicator (does (SZ? L X))) Xs)))
    where
    hP : ∀ v → Nz v → total (λ X → k X v) Xs ≡ P
    hP v (i , vi) = sym (count-nonzero L v e0 i zero vi e0nz)
    hc : ∀ X → total (k X) (Z M) ≡ κ * indicator (does (SZ? L X))
    hc X = trans (nonzero-kernel-count L X) (NP.*-comm (indicator (does (SZ? L X))) κ)
    hb : ∀ X → bad X ≤ total (k X) Bd
    hb X = ind≤ (total (k X) Bd)
