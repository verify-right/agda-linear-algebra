{-# OPTIONS --safe --without-K #-}
-- Square-zero matrices of a given rank with a given vector in the kernel, and their invariance under conjugation.
--
-- `Q L X v` says: X (a matrix given by rows) satisfies X·X = 0, has rank L, and X·v = 0. All three conditions are
-- decidable (`Q?`). Conjugation by an invertible pair (g, h) maps Q-matrices to Q-matrices and v to g·v
-- (`Q-conj`), and is undone by conjugation with (h, g) (`Q-conj⁻¹`): the symmetry behind the random-kernel bound
-- (atg_11 §6).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SquareZero {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as NP
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Fin.Properties using (_≟_; all?)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Product using (_×-dec_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; Kernel; dot; dot-cong; module Solve)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (V; _∙_)
open import LinearAlgebra.KernelCount isField inverse using (kernel?)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; rank-cong; dot-sym)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ≈-sym; ∙-congˡ; ∙-congʳ)
open import LinearAlgebra.Conjugation isField inverse nontrivial
  using (conj; conj-mul; conj-zero; conj-square-zero; conj-rank; conj-kernel; conj-kernel⁻¹; act; act-act)
open import LinearAlgebra.MatrixVec isField inverse nontrivial using (Mat; mat; unmat; mat-unmat; unmat-mat; cj; mat-cj; cj-cj)
open CommutativeRing Field using (0#)

SZ : ∀ {n} → ℕ → Mat n → Set
SZ L X = (∀ i j → (mat X ∙ mat X) i j ≡ 0#) × Solve.rank (mat X) ≡ L

-- Vectors of coordinates and functional rows.
acts : ∀ {n} → Matrix n n → V n → V n
acts g v = tabulate (λ a → act g (lookup v) a)

lookup-acts : ∀ {n} (g : Matrix n n) (v : V n) a → lookup (acts g v) a ≡ act g (lookup v) a
lookup-acts g v a = lookup∘tabulate (λ a → act g (lookup v) a) a

SZ? : ∀ {n} L (X : Mat n) → Dec (SZ L X)
SZ? {n} L X = all? (λ i → all? (λ j → (mat X ∙ mat X) i j ≟ 0#)) ×-dec (Solve.rank (mat X) NP.≟ L)
  where
  _×-dec′_ = _×-dec_

Q : ∀ {n} → ℕ → Mat n → V n → Set
Q L X v = SZ L X × Kernel (mat X) (lookup v)

Q? : ∀ {n} L (X : Mat n) (v : V n) → Dec (Q L X v)
Q? L X v = SZ? L X ×-dec kernel? (mat X) (lookup v)

private
  dot-congˡ : ∀ {n} (r s x : Row n) → (∀ i → r i ≡ s i) → dot r x ≡ dot s x
  dot-congˡ r s x e = trans (dot-sym r x) (trans (dot-cong x e) (dot-sym x s))

  kernel-transport : ∀ {n} {A B : Matrix n n} {x y : Row n} → A ≈ B → (∀ i → x i ≡ y i) → Kernel B y → Kernel A x
  kernel-transport {A = A} {B} e ex kb a = trans (dot-congˡ (A a) (B a) _ (e a)) (trans (dot-cong (B a) ex) (kb a))

acts-acts : ∀ {n} (g h : Matrix n n) → h ∙ g ≈ Id n → ∀ (v : V n) → acts h (acts g v) ≡ v
acts-acts g h HG v = trans (tabulate-cong (λ a → trans (dot-cong (h a) (lookup-acts g v)) (act-act g h HG (lookup v) a))) (tabulate∘lookup v)

module _ {n} (g h : Matrix n n) (GH : g ∙ h ≈ Id n) (HG : h ∙ g ≈ Id n) where

  -- Conjugation carries Q-matrices and their kernel vectors to Q-matrices.
  Q-conj : ∀ L (X : Mat n) v → Q L X v → Q L (cj g h X) (acts g v)
  Q-conj L X v ((sz , rk) , ker) = (sz′ , rk′) , ker′
    where
    e = mat-cj g h X
    sz′ : ∀ i j → (mat (cj g h X) ∙ mat (cj g h X)) i j ≡ 0#
    sz′ i j = trans (∙-congˡ (mat (cj g h X)) e i j) (trans (∙-congʳ (conj g h (mat X)) e i j) (conj-square-zero g h HG (mat X) sz i j))
    rk′ : Solve.rank (mat (cj g h X)) ≡ _
    rk′ = trans (rank-cong e) (trans (conj-rank g h GH HG (mat X)) rk)
    ker′ : Kernel (mat (cj g h X)) (lookup (acts g v))
    ker′ = kernel-transport e (λ a → lookup-acts g v a) (conj-kernel g h HG (mat X) (lookup v) ker)


Q-conj⁻¹ : ∀ {n} (g h : Matrix n n) → g ∙ h ≈ Id n → h ∙ g ≈ Id n → ∀ L (X : Mat n) v →
  Q L (cj g h X) (acts g v) → Q L X v
Q-conj⁻¹ g h GH HG L X v qy = subst (λ Z → Q L Z v) (cj-cj g h HG X)
  (subst (Q L (cj h g (cj g h X))) (acts-acts g h HG v) (Q-conj h g HG GH L (cj g h X) (acts g v) qy))
