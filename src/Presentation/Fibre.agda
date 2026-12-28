{-# OPTIONS --safe --without-K #-}
-- The intermediate fibre of a composite relation has exactly q^(nullity M) elements when nonempty.
--
-- For R(x,y) : Ax + By = 0 and S(y,z) : Cy + Dz = 0 over F_q (`Presentation.Compose`), the witnesses
-- over (x,z) are the solutions of M y = v(x,z). If one exists, translation y ↦ y − y₀ is a bijection onto
-- ker M (`LinearAlgebra.SolutionCount.solution-count`), so
--     #{y : R(x,y) ∧ S(y,z)} = q^(b − rank M) · [Comp(x,z)]            (`contraction`)
-- in ℕ: contraction of the indicator matrices of R and S is q^nullity(M) times the indicator of the composite.
-- Mapped into a field of characteristic p the factor q^nullity(M) vanishes when nullity M > 0, so the
-- weighted composite can be 0 although the composite relation is inhabited.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; _^_; _*_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (Σ; ∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
module Presentation.Fibre {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_; all?)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Nullary.Decidable using (_×?_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; module Solve)
open import LinearAlgebra.SolutionCount isField inverse nontrivial using (solution?; solution-count)
open import Counting.FunctionCount using (countF; countF-bijection)
open import Algebra.Bundles using (CommutativeRing)
open import Counting.Finite using (vectors; Finite; count; indicator)
import Data.Nat.Properties as ℕP
open import Data.Vec.Base using (lookup)
open import Data.Empty using (⊥-elim)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum-cong-≋) renaming (sum-replicate-zero to zeros)
open import Relation.Nullary using (¬_)
open CommutativeRing Field using (0#) renaming (_+_ to _⊞_)
open import Presentation.Compose isField inverse nontrivial
open import Presentation.Image isField inverse nontrivial using (annihilator)

module _ {m n a b c : ℕ} (A : Matrix m a) (B : Matrix m b) (C : Matrix n b) (D : Matrix n c) (x : Row a) (z : Row c) where

  R? : ∀ y → Dec (R A B C D x y)
  R? y = all? (λ i → (dot (A i) x ⊞ dot (B i) y) ≟ 0#)

  S? : ∀ y → Dec (S A B C D y z)
  S? y = all? (λ i → (dot (C i) y ⊞ dot (D i) z) ≟ 0#)

  RS? : ∀ y → Dec (R A B C D x y × S A B C D y z)
  RS? y = R? y ×? S? y

  Comp? : Dec (Comp A B C D x z)
  Comp? = all? (λ k → dot (annihilator (M A B C D) k) (v A B C D x z) ≟ 0#)

  -- Counting the witnesses equals counting the solutions of M y = v.
  witnesses≡solutions : countF RS? ≡ countF (solution? (M A B C D) (v A B C D x z))
  witnesses≡solutions = countF-bijection RS? (solution? (M A B C D) (v A B C D x z)) (λ f → f) (λ f → f)
    (λ e → e) (λ e → e) (λ f _ → refl) (λ f _ → refl)
    (λ e s i → trans (sym (dot-cong (M A B C D i) e)) (s i))
    (λ y (r , s) → to-solves A B C D x y z r s) (λ y sol → from-solves A B C D x y z sol)

  -- If the composite holds, the fibre has q^nullity(M) elements.
  fibre-count : Comp A B C D x z → countF RS? ≡ q ^ Solve.nullity (M A B C D)
  fibre-count comp = trans witnesses≡solutions
    (solution-count (M A B C D) (v A B C D x z) y₀ (to-solves A B C D x y₀ z r₀ s₀))
    where
    w = reconstruct A B C D x z comp
    y₀ = proj₁ w
    r₀ = proj₁ (proj₂ w)
    s₀ = proj₂ (proj₂ w)

  -- No witnesses: the count is 0.
  empty-count : ¬ Comp A B C D x z → countF RS? ≡ 0
  empty-count ¬comp = trans (sum-cong-≋ {Finite.size E} (λ i → none (lookup (Finite.to E i)))) (zeros (Finite.size E))
    where
    E = vectors q b
    none′ : ∀ y (d : Dec (R A B C D x y × S A B C D y z)) → indicator (does d) ≡ 0
    none′ y (yes (r , s)) = ⊥-elim (¬comp (project A B C D x z (y , r , s)))
    none′ y (no _) = refl
    none : ∀ y → indicator (does (RS? y)) ≡ 0
    none y = none′ y (RS? y)

  -- Contraction of indicator matrices: Σ_y 1_R(x,y)·1_S(y,z) = q^nullity(M) · 1_Comp(x,z).
  contraction : countF RS? ≡ (if does Comp? then q ^ Solve.nullity (M A B C D) else 0)
  contraction with Comp?
  ... | yes comp = fibre-count comp
  ... | no ¬comp = empty-count ¬comp
