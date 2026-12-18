{-# OPTIONS --safe --without-K #-}
-- Conjugation-invariance of the number of square-zero matrices of rank L that kill a vector.
--
-- Over the enumeration of all M × M matrices (`Probability.Finite.vectors`), the number of X with Q L X v is the
-- same for v and for g·v when g is invertible (`count-acts`). Hence, since invertible matrices act transitively on
-- nonzero vectors (`LinearAlgebra.Transitive`), it is the same for all nonzero v (`count-nonzero`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SquareZeroSymmetry {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import Data.Fin.Base using (Fin)
open import Data.Vec.Base using (lookup)
open import Data.Vec.Properties using (tabulate∘lookup; tabulate-cong)
open import Data.Product.Base using (_,_)
open import LinearAlgebra.Transitive isField inverse nontrivial using (transitive)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (V; space; _∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
open import LinearAlgebra.MatrixVec isField inverse nontrivial using (Mat; cj; cj-cj)
open import LinearAlgebra.SquareZero isField inverse nontrivial using (Q; Q?; Q-conj; Q-conj⁻¹; acts)
open CommutativeRing Field using (0#)
open import Counting.Finite using (indicator; does-⇔)
open import Probability.FixedWeight using (count; total)
import Probability.Finite as PF
import Probability.Multiset

-- The number of Q-matrices for v equals the number for g·v.
count-acts : ∀ {M} (g h : Matrix M M) → g ∙ h ≈ Id M → h ∙ g ≈ Id M → ∀ L (v : V M) →
  total (λ X → indicator (does (Q? L X (acts g v)))) (PF.Finite.elements (PF.vectors≡ (space M) M))
  ≡ total (λ X → indicator (does (Q? L X v))) (PF.Finite.elements (PF.vectors≡ (space M) M))
count-acts {M} g h GH HG L v = trans
  (Probability.Multiset.bijection _≟X_ _≟X_ (cj g h) (cj h g) (cj-cj g h HG) (cj-cj h g GH)
    (λ X → indicator (does (Q? L X (acts g v)))) Xs Xs once′ once′)
  (Probability.FixedWeight.total-cong
    (λ X → cong indicator (does-⇔ (Q-conj⁻¹ g h GH HG L X v) (Q-conj g h GH HG L X v) (Q? L (cj g h X) (acts g v)) (Q? L X v))) Xs)
  where
  FM = PF.vectors≡ (space M) M
  Xs = PF.Finite.elements FM
  _≟X_ = PF.Finite._≟_ FM
  once′ : ∀ X → count (λ Y → does (Y ≟X X)) Xs ≡ 1
  once′ X = trans (Probability.FixedWeight.count-cong (λ Y → PF.Finite.does-sym FM Y X) Xs) (PF.Finite.once FM X)

-- All nonzero vectors kill the same number of square-zero matrices of rank L.
count-nonzero : ∀ {M} L (v w : V M) (i j : Fin M) → lookup v i ≢ 0# → lookup w j ≢ 0# →
  total (λ X → indicator (does (Q? L X w))) (PF.Finite.elements (PF.vectors≡ (space M) M))
  ≡ total (λ X → indicator (does (Q? L X v))) (PF.Finite.elements (PF.vectors≡ (space M) M))
count-nonzero L v w i j vi wj with transitive i j (lookup v) (lookup w) vi wj
... | g , h , (GH , HG) , act-eq =
  subst (λ u → total (λ X → indicator (does (Q? L X u))) Xs ≡ total (λ X → indicator (does (Q? L X v))) Xs)
    (trans (tabulate-cong act-eq) (tabulate∘lookup w)) (count-acts g h GH HG L v)
  where Xs = PF.Finite.elements (PF.vectors≡ (space _) _)
