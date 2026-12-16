{-# OPTIONS --safe --without-K #-}
-- Relative rank through kernel generators, over a finite field 𝔽_q.
--   * `rel-kernel`: rank [X;B] = rank B + rank (X·K_B), where K_B lists generators of ker B.
--     So rel(X,B) = rank [X;B] − rank B is the rank of X restricted to ker B.
--   * `rel-image`: for f = (· M), rel(A·M, B) = rank (A·(M·K_B)).
--     Dually, (f⁻¹ rowspace B)^⊥ = M·(ker B), so the right side is rel(A, f⁻¹B) computed from
--     kernel generators M·K_B of f⁻¹B; this is the preimage law rel(f(A),B) = rel(A,f⁻¹B) with
--     f⁻¹B presented by its kernel. A row presentation of f⁻¹B is not constructed here.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankPreimage {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_+_)
open import Data.Nat.Properties using (+-cancelʳ-≡; +-assoc)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; Kernel; dot; module Solve)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum-cong-≋)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ∙-assoc)
open import LinearAlgebra.KernelBasis isField inverse nontrivial using (K)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM)
open import LinearAlgebra.RankSubmodular isField inverse nontrivial using (same-kernel; restrict)

rank-same-kernel : ∀ {p q n} (P : Matrix p n) (Q : Matrix q n) →
  (∀ x → Kernel P x → Kernel Q x) → (∀ x → Kernel Q x → Kernel P x) →
  Solve.rank P ≡ Solve.rank Q
rank-same-kernel P Q in-Q in-P = +-cancelʳ-≡ (Solve.nullity P) _ _
  (trans (Solve.rank-nullity P) (trans (sym (Solve.rank-nullity Q))
    (cong (Solve.rank Q +_) (sym (same-kernel P Q in-Q in-P)))))

-- Entrywise equal matrices have equal rank.
rank-cong : ∀ {m n} {X Y : Matrix m n} → X ≈ Y → Solve.rank X ≡ Solve.rank Y
rank-cong {X = X} {Y} e = rank-same-kernel X Y
  (λ x k i → trans (sym (row e x i)) (k i)) (λ x k i → trans (row e x i) (k i))
  where
  row : ∀ {A B : Matrix _ _} → A ≈ B → ∀ x i → dot (A i) x ≡ dot (B i) x
  row {A} {B} e x i = sum-cong-≋ (λ j → cong (λ a → CommutativeRing._*_ Field a (x j)) (e i j))

rel-kernel : ∀ {p b n} (X : Matrix p n) (B : Matrix b n) →
  Solve.rank (stackM X B) ≡ Solve.rank B + Solve.rank (X ∙ K B)
rel-kernel X B = +-cancelʳ-≡ (Solve.nullity (X ∙ K B)) _ _
  (trans (cong (Solve.rank (stackM X B) +_) (sym (restrict X B)))
  (trans (Solve.rank-nullity (stackM X B))
  (trans (sym (Solve.rank-nullity B))
  (trans (cong (Solve.rank B +_) (sym (Solve.rank-nullity (X ∙ K B))))
  (sym (+-assoc (Solve.rank B) _ _))))))

rel-image : ∀ {a b n p} (A : Matrix a n) (M : Matrix n p) (B : Matrix b p) →
  Solve.rank (stackM (A ∙ M) B) ≡ Solve.rank B + Solve.rank (A ∙ (M ∙ K B))
rel-image A M B = trans (rel-kernel (A ∙ M) B) (cong (Solve.rank B +_) (rank-cong (∙-assoc A M (K B))))
