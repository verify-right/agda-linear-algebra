{-# OPTIONS --safe --without-K #-}
-- The saturation of a sum of two lattices, from a basis of the intersection.
--
-- Let the columns of [W | U] and of [W | V] be bases of lattices L₁, L₂ ⊂ ℤⁿ with L₁ ∩ L₂ = span W.
-- Then the columns of A = [W | U | V] are linearly independent (`Matrix.SumIndependence`) and generate
-- L₁ + L₂. Hence A = J·F, where the columns of J are a basis of the saturation of L₁ + L₂ and F is a
-- square integer matrix (`Arithmetic.KernelDimension.split-square`) with |det F| = [sat(L₁+L₂) : L₁+L₂] ≥ 1
-- (`Arithmetic.SaturationBasis.abs-det-index`).
-- Source of the application: supermodularity of the covolume, Chen–Yuan, arXiv:2611.28474v2.
module Arithmetic.SumIndependence where

open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (∣_∣; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃; _,_; proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing; Group)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.BlockCat (CommutativeRing.semiring ZP.+-*-commutativeRing) using (hcat)
open import Matrix.Determinant ZP.+-*-commutativeRing using (det)
open import Matrix.SumIndependence ZP.+-*-commutativeRing using (Independent; MeetsIn; sum-independent)
open import Integer.Smith using (Result; smith)
open import Group.ExactIndex using (Order)
open import Arithmetic.Saturation using (Split; saturate)
open import Arithmetic.MatrixIndex using (Index; index; matrix-index; module Quot)
open import Arithmetic.SaturationBasis using (abs-det-index)
open import Arithmetic.KernelDimension using (square-split)

-- A finite group has at least one element.
order-positive : ∀ {a ℓ} {G : Group a ℓ} {h} → Order G h → ∃ λ i → h ≡ suc i
order-positive {G = G} o = inhabited (proj₁ (Order.covers o (Group.ε G)))
  where
  inhabited : ∀ {h} → Fin h → ∃ λ i → h ≡ suc i
  inhabited {suc i} _ = i , refl

-- A saturation basis J of the column lattice of A, with A = J·F, F square and |det F| = 1 + excess,
-- the index of the lattice in its saturation.
record SaturationBasis {n k} (A : Matrix n k) : Set where
  field
    splitting : Split A k
    excess : ℕ
    index-F : Index (Split.F splitting) (suc excess)
    det-F : ∣ det (Split.F splitting) ∣ ≡ suc excess
  open Split splitting public

saturation-basis : ∀ {n k} (A : Matrix n k) → Independent A → SaturationBasis A
saturation-basis {n} {k} A ind = build (square-split ind (saturate A))
  where
  build : Split A k → SaturationBasis A
  build s = with-index (matrix-index F full)
    where
    open Split s
    with-index : ∀ {h} → Index F h → SaturationBasis A
    with-index ix = positive ix (order-positive ix)
      where
      positive : ∀ {h} → Index F h → (∃ λ i → h ≡ suc i) → SaturationBasis A
      positive ix (i , refl) = record
        { splitting = s ; excess = i ; index-F = ix ; det-F = abs-det-index F full ix }

-- The saturation basis of L₁ + L₂.
sum-saturation : ∀ {n p q m} (W : Matrix n p) (U : Matrix n q) (V : Matrix n m) →
  Independent (hcat W U) → Independent (hcat W V) → MeetsIn (hcat W U) (hcat W V) W →
  SaturationBasis (hcat (hcat W U) V)
sum-saturation W U V indU indV meet = saturation-basis (hcat (hcat W U) V) (sum-independent indU indV meet)
