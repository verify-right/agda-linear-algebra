{-# OPTIONS --safe --without-K #-}
-- Regression: three distinct lines in 𝔽₂², A = ⟨(1,0)⟩, B = ⟨(0,1)⟩, C = ⟨(1,1)⟩.
-- Pair and sum ranks compute by refl. Grassmann's formula gives the intersection ranks.
module LinearAlgebra.ThreeLinesF2 where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; isField; inverse; nontrivial)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Field; module Solve)
open import Data.Nat.Properties using (+-cancelˡ-≡)
open import LinearAlgebra.Grassmann isField inverse nontrivial using (grassmann)
open import Freyd.FieldKernel isField inverse nontrivial using (fieldWeakKernel)
open import Freyd.RowIntersection Field using (module Pullback)

a b c : Fin 2 → F
a zero = i
a (suc _) = o
b zero = o
b (suc _) = i
c _ = i

private
  pair : (Fin 2 → F) → (Fin 2 → F) → Matrix 2 2
  pair x y zero = x
  pair x y (suc _) = y

  triple : Matrix 3 2
  triple zero = a
  triple (suc zero) = b
  triple (suc (suc _)) = c

  line : (Fin 2 → F) → Matrix 1 2
  line x _ = x

line-rank : Solve.rank (line a) ≡ 1
line-rank = refl

pair-AB : Solve.rank (pair a b) ≡ 2
pair-AB = refl

pair-AC : Solve.rank (pair a c) ≡ 2
pair-AC = refl

pair-BC : Solve.rank (pair b c) ≡ 2
pair-BC = refl

sum-ABC : Solve.rank triple ≡ 2
sum-ABC = refl

private
  module AB = Pullback fieldWeakKernel (line a) (line b)
  module AC = Pullback fieldWeakKernel (line a) (line c)
  module BC = Pullback fieldWeakKernel (line b) (line c)
  module A-BC = Pullback fieldWeakKernel (line a) (pair b c)

intersection-AB : Solve.rank AB.intersection ≡ 0
intersection-AB = +-cancelˡ-≡ 2 _ 0 (grassmann (line a) (line b))

intersection-AC : Solve.rank AC.intersection ≡ 0
intersection-AC = +-cancelˡ-≡ 2 _ 0 (grassmann (line a) (line c))

intersection-BC : Solve.rank BC.intersection ≡ 0
intersection-BC = +-cancelˡ-≡ 2 _ 0 (grassmann (line b) (line c))

intersection-A-BC : Solve.rank A-BC.intersection ≡ 1
intersection-A-BC = +-cancelˡ-≡ 2 _ 1 (grassmann (line a) (pair b c))

open import LinearAlgebra.ThreeSubspaceDefect isField inverse nontrivial
  using (defectDimension; defectPresentation; defect-presentation-dimension)
open import Algebra.Bundles using (CommutativeRing)
open import Freyd.Presentation (CommutativeRing.semiring Field) using (Obj)

defect-rank : defectDimension (line a) (line b) (line c) ≡ 1
defect-rank = refl

defect-quotient-dimension : Solve.nullity (Obj.ρ (defectPresentation (line a) (line b) (line c))) ≡ 1
defect-quotient-dimension = defect-presentation-dimension (line a) (line b) (line c)
