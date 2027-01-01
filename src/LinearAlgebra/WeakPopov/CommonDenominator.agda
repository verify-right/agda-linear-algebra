{-# OPTIONS --safe --without-K #-}
-- The invariants of a reduced basis sum to minus the determinant degree.
--
-- A square matrix M over K(x) is written with a common denominator as M = B/h, with B ∈ K[x]^{n×n},
-- det B ≠ 0 and 0 ≠ h ∈ K[x] of degree e (`Fraction`). Its determinant degree is
--   deg det M = deg det B − n·e        (`det-degree`; deg det B = Σ ρᵢ by `Square.square-reduced`),
-- where ρᵢ are the row degrees of the weak Popov form of B. The invariants of the reduced rows are
-- dᵢ = e − ρᵢ (`invariants`), and `invariant-sum` is  Σ dᵢ = −deg det M.
-- With M the matrix of the U-basis in a V-basis, deg det M is the index of the transition V → U.
-- Reference: F. Hess, Computing Riemann–Roch spaces in algebraic function fields and related
--   topics, J. Symbolic Comput. 33 (2002) 425–445, doi:10.1006/jsco.2001.0513, §4 and Cor. 9.1.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Nat.Base using (ℕ)
module LinearAlgebra.WeakPopov.CommonDenominator {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  {n : ℕ}
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; _·_; ·-cong)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; Zero)
open import LinearAlgebra.WeakPopov.Square isField _≟_ inverse 1≢0 {n} using (degrees; square-reduced)
open import Matrix.DeterminantTopCoefficient isField using (total)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix)
open import Matrix.Determinant polyRing using (det)
open import Data.Nat.Base as ℕ using (zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Vec.Base using (tabulate)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Integer.Solver using (module +-*-Solver)
open import Relation.Nullary using (¬_)
import Relation.Binary.PropositionalEquality as P

-- A matrix over K(x) as B/h.
record Fraction : Set where
  field
    num : Matrix n n
    num-nz : ¬ Zero (det num)
    den : Poly
    den-degree : ℕ
    den-deg : Degree den den-degree
open Fraction public

-- Σ over Fin m in ℤ.
sumℤ : ∀ {m} → (Fin m → ℤ) → ℤ
sumℤ {zero} f = + 0
sumℤ {suc m} f = f Fin.zero ℤ.+ sumℤ (λ i → f (Fin.suc i))

module _ (F : Fraction) where
  -- Row degrees ρᵢ of the weak Popov form of the numerator.
  ρ : Fin n → ℕ
  ρ = degrees (num F) (num-nz F)

  -- deg det B = Σ ρᵢ.
  num-degree : Degree (det (num F)) (total (tabulate ρ))
  num-degree = square-reduced (num F) (num-nz F)

  -- deg det (B/h) = deg det B − n·deg h.
  det-degree : ℤ
  det-degree = + total (tabulate ρ) ℤ.- + (n ℕ.* den-degree F)

  -- dᵢ = deg h − ρᵢ.
  invariants : Fin n → ℤ
  invariants i = + den-degree F ℤ.- + ρ i

private
  open +-*-Solver using (solve; _:=_; _:+_; _:-_; :-_)

  diff-sum : ∀ m e (r : Fin m → ℕ) → sumℤ (λ i → + e ℤ.- + r i) ≡ ℤ.- (+ total (tabulate r) ℤ.- + (m ℕ.* e))
  diff-sum zero e r = P.refl
  diff-sum (suc m) e r = P.trans (P.cong (λ w → (+ e ℤ.- + r Fin.zero) ℤ.+ w) (diff-sum m e (λ i → r (Fin.suc i))))
    (P.trans (solve 4 (λ a b c t → (a :- b) :+ (:- (t :- c)) := :- ((b :+ t) :- (a :+ c))) P.refl
      (+ e) (+ r Fin.zero) (+ (m ℕ.* e)) (+ total (tabulate (λ i → r (Fin.suc i)))))
      (P.sym (P.cong₂ (λ u v → ℤ.- (u ℤ.- v)) (ℤP.pos-+ (r Fin.zero) (total (tabulate (λ i → r (Fin.suc i)))))
        (ℤP.pos-+ e (m ℕ.* e)))))

-- Σ dᵢ = −deg det (B/h).
invariant-sum : ∀ F → sumℤ (invariants F) ≡ ℤ.- det-degree F
invariant-sum F = diff-sum n (den-degree F) (ρ F)
