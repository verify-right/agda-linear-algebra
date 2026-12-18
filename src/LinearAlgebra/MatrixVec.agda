{-# OPTIONS --safe --without-K #-}
-- Square matrices as vectors of rows (the enumerated carrier of `Probability.Finite.vectors`), with conjugation as a
-- bijection of that carrier.
--
-- `mat`/`unmat` convert between `Vec (V n) n` and `Matrix n n`; they are inverse (`unmat-mat`, `mat-unmat`).
-- For g·h = h·g = I, `cj g h X` (conjugation g·X·h) is a bijection of `Vec (V n) n` with inverse `cj h g` (`cj-cj`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.MatrixVec {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Vec.Base using (Vec; lookup; tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate∘lookup; tabulate-cong)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (V; _∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
open import LinearAlgebra.Conjugation isField inverse nontrivial using (conj; conj-inv)

Mat : ℕ → Set
Mat n = Vec (V n) n

mat : ∀ {n} → Mat n → Matrix n n
mat X i j = lookup (lookup X i) j

unmat : ∀ {n} → Matrix n n → Mat n
unmat A = tabulate (λ i → tabulate (A i))

mat-unmat : ∀ {n} (A : Matrix n n) → mat (unmat A) ≈ A
mat-unmat A i j = trans (cong (λ r → lookup r j) (lookup∘tabulate (λ i → tabulate (A i)) i)) (lookup∘tabulate (A i) j)

unmat-cong : ∀ {n} {A B : Matrix n n} → A ≈ B → unmat A ≡ unmat B
unmat-cong e = tabulate-cong (λ i → tabulate-cong (e i))

unmat-mat : ∀ {n} (X : Mat n) → unmat (mat X) ≡ X
unmat-mat X = trans (tabulate-cong (λ i → tabulate∘lookup (lookup X i))) (tabulate∘lookup X)

cj : ∀ {n} (g h : Matrix n n) → Mat n → Mat n
cj g h X = unmat (conj g h (mat X))

-- mat commutes with conjugation up to ≈.
mat-cj : ∀ {n} (g h : Matrix n n) X → mat (cj g h X) ≈ conj g h (mat X)
mat-cj g h X = mat-unmat (conj g h (mat X))

open import LinearAlgebra.TensorKernel isField inverse nontrivial using (≈-trans; ∙-congˡ; ∙-congʳ)

conj-cong : ∀ {n} (g h : Matrix n n) {A B : Matrix n n} → A ≈ B → conj g h A ≈ conj g h B
conj-cong g h e = ∙-congˡ h (∙-congʳ g e)

-- Conjugation by (h, g) inverts conjugation by (g, h).
cj-cj : ∀ {n} (g h : Matrix n n) → h ∙ g ≈ Id n → ∀ X → cj h g (cj g h X) ≡ X
cj-cj g h HG X = trans (unmat-cong (≈-trans (conj-cong h g (mat-unmat (conj g h (mat X)))) (conj-inv g h HG (mat X)))) (unmat-mat X)
