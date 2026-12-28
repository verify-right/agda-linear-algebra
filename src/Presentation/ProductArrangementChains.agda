{-# OPTIONS --safe --without-K #-}
-- Chains of a product arrangement are tensor products of chains, constraints included.
--
-- 𝒜 = (ker R₀, …, ker R_{m−1}) in Fⁿ and ℬ = (ker S₀, …, ker S_{m′−1}) in Fᵖ over a finite field (each Rᵢ : r × n,
-- Sⱼ : s × p). The product arrangement in Fⁿ ⊗ Fᵖ (values as n × p matrices C) has the constraints Rᵢ C = 0 (i ∈ I)
-- and C Sⱼᵀ = 0 (j ∈ J) at the subset I ++ J (`ProductConstrained`). Stacking the constraint matrices of a subset
-- (`stackU`, rows outside the subset zero) turns this into `Presentation.TensorIntersection.Constrained`, so at every
-- (I, J) the admissible values are exactly K_I c L_Jᵀ for a unique coefficient matrix c (`chain-values`): with
-- `Presentation.ProductSubsets.Chains`, Ĉ(𝒜 ⊠ ℬ) ≅ Ĉ(𝒜) ⊗ Ĉ(ℬ) as constrained chain modules, the differential being
-- d_A ⊗ 1 + σ_A ⊗ d_B (`ProductSubsets.differential`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Presentation.ProductArrangementChains {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  {m m′ r s n p : ℕ} (Rs : Fin m → Fin r → Fin n → Fin q) (Ss : Fin m′ → Fin s → Fin p → Fin q) where

open import Data.Nat.Base using (_*_)
open import Data.Fin.Base using (combine; quotient; remainder)
open import Data.Fin.Properties using (_≟_; remQuot-combine)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Vec.Base using (Vec; lookup)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (_ᵀ)
open import Presentation.Image isField inverse nontrivial using (dot-zeroRow)
open CommutativeRing Field using (0#)
import Presentation.TensorIntersection isField inverse nontrivial as TI
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)

-- Constraint rows of a subset: row (i, j) is row j of Rᵢ when i ∈ U and zero otherwise.
stackU : ∀ {k t w} → (Fin k → Fin t → Fin w → Fin q) → Vec Bool k → Matrix (k * t) w
stackU {k} {t} Ms U x = if lookup U (quotient {k} t x) then Ms (quotient {k} t x) (remainder {k} t x) else λ _ → 0#

-- The product constraints at I ++ J, for a value C : n × p.
ProductConstrained : Vec Bool m → Vec Bool m′ → Matrix n p → Set
ProductConstrained I J C =
  (∀ i → lookup I i ≡ true → ∀ a j → (Rs i ∙ C) a j ≡ 0#) × (∀ j → lookup J j ≡ true → ∀ a b → (C ∙ (Ss j ᵀ)) a b ≡ 0#)

private
  open import Presentation.Image isField inverse nontrivial using (dot-zeroVec)
  open import LinearAlgebra.RankTranspose isField inverse nontrivial using (dot-sym)
  open import Data.Fin.Base using (remQuot)

  quot-comb : ∀ {k} t (i : Fin k) (a : Fin t) → quotient {k} t (combine i a) ≡ i
  quot-comb t i a = cong proj₁ (remQuot-combine i a)
  rem-comb : ∀ {k} t (i : Fin k) (a : Fin t) → remainder {k} t (combine i a) ≡ a
  rem-comb t i a = cong proj₂ (remQuot-combine i a)

  -- Rows of the stacked matrix: the selected row, or zero.
  row-on : ∀ {k t w} (Ms : Fin k → Fin t → Fin w → Fin q) (U : Vec Bool k) i a → lookup U i ≡ true →
    ∀ c → stackU Ms U (combine {k} {t} i a) c ≡ Ms i a c
  row-on {k} {t} Ms U i a e c rewrite quot-comb t i a | rem-comb t i a | e = refl

  row-off : ∀ {k t w} (Ms : Fin k → Fin t → Fin w → Fin q) (U : Vec Bool k) x →
    lookup U (quotient {k} t x) ≡ false → ∀ c → stackU Ms U x c ≡ 0#
  row-off {k} {t} Ms U x e c rewrite e = refl

-- The product constraints are the tensor-intersection constraints of the stacked matrices.
to-constrained : ∀ I J C → ProductConstrained I J C → TI.Constrained (stackU Rs I) (stackU Ss J) C
to-constrained I J C (pr , ps) = left , right
  where
  left : ∀ x j → (stackU Rs I ∙ C) x j ≡ 0#
  left x j with lookup I (quotient {m} r x) in e
  ... | true = pr (quotient {m} r x) e (remainder {m} r x) j
  ... | false = dot-zeroRow (λ _ → 0#) (λ c → C c j) (λ _ → refl)
  right : ∀ a x → (C ∙ (stackU Ss J ᵀ)) a x ≡ 0#
  right a x with lookup J (quotient {m′} s x) in e
  ... | true = ps (quotient {m′} s x) e a (remainder {m′} s x)
  ... | false = dot-zeroVec (C a)

from-constrained : ∀ I J C → TI.Constrained (stackU Rs I) (stackU Ss J) C → ProductConstrained I J C
from-constrained I J C (l , rt) = left , right
  where
  left : ∀ i → lookup I i ≡ true → ∀ a j → (Rs i ∙ C) a j ≡ 0#
  left i e a j = trans (dot-congˡ (λ c → sym (row-on Rs I i a e c))) (l (combine {m} {r} i a) j)
    where
    dot-congˡ : (∀ c → Rs i a c ≡ stackU Rs I (combine {m} {r} i a) c) → dot (Rs i a) (λ c → C c j) ≡ dot (stackU Rs I (combine {m} {r} i a)) (λ c → C c j)
    dot-congˡ z = trans (dot-sym (Rs i a) (λ c → C c j)) (trans (LinearAlgebra.Elimination.dot-cong isField _≟_ inverse (λ c → C c j) z) (dot-sym (λ c → C c j) (stackU Rs I (combine {m} {r} i a))))
      where import LinearAlgebra.Elimination
  right : ∀ j → lookup J j ≡ true → ∀ a b → (C ∙ (Ss j ᵀ)) a b ≡ 0#
  right j e a b = trans (LinearAlgebra.Elimination.dot-cong isField _≟_ inverse (C a) (λ c → sym (row-on Ss J j b e c))) (rt a (combine {m′} {s} j b))
    where import LinearAlgebra.Elimination

-- Admissible values at (I, J) are exactly K_I c L_Jᵀ, with unique coefficients.
chain-values : ∀ I J C → ProductConstrained I J C → (TI.embed (stackU Rs I) (stackU Ss J) (TI.coefficients (stackU Rs I) (stackU Ss J) C)) ≈ C
chain-values I J C pc = TI.existence (stackU Rs I) (stackU Ss J) C (to-constrained I J C pc)

values-admissible : ∀ I J c → ProductConstrained I J (TI.embed (stackU Rs I) (stackU Ss J) c)
values-admissible I J c = from-constrained I J _ (TI.preservation (stackU Rs I) (stackU Ss J) c)
