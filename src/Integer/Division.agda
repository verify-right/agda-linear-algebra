{-# OPTIONS --safe --without-K #-}
module Integer.Division where

import Data.Integer.Properties as Z
open import Data.Integer.Base using (+_)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Freyd.ColumnImage Z.+-*-commutativeRing using (Image; turn)
open import Freyd.Division Z.+-*-commutativeRing using (module Solve)
open import Freyd.Factor Z.+-*-commutativeRing using (Reflects; Factors; factor; project)
open import Freyd.Monic Z.+-*-commutativeRing using (Mono; reflects; module Decide)
open import Freyd.Presentation (CommutativeRing.semiring Z.+-*-commutativeRing) using (Map; Obj)
open import Freyd.Cokernel (CommutativeRing.semiring Z.+-*-commutativeRing) using (stack)
open import Integer.PrincipalIdeal using (member?)
open import Integer.WeakKernel using (integerWeakKernel)
open import Function.Bundles using (module Equivalence)
open import Relation.Nullary using (Dec; yes; no)

open Solve integerWeakKernel (λ g → member? g (+ 1)) public

image? : ∀ {m n p} (A : Matrix m n) (B : Matrix m p) → Dec (Image A B)
image? A B with through? (A ᵀ) (B ᵀ)
... | yes h = yes (Equivalence.from (turn A B) h)
... | no ne = no λ h → ne (Equivalence.to (turn A B) h)

factor? : ∀ {X Y Z} (f : Map Y Z) (g : Map X Z) → Reflects f → Dec (Factors f g)
factor? {Z = Z} f g mono with through? (stack (Obj.ρ Z) (Map.datum f)) (Map.datum g)
... | yes h = yes (factor f g mono h)
... | no ne = no λ h → ne (project f g h)

mono? : ∀ {Y Z} (f : Map Y Z) → Dec (Mono f)
mono? f = Decide.mono? integerWeakKernel (λ g → member? g (+ 1)) f

through-mono? : ∀ {X Y Z} (f : Map Y Z) (g : Map X Z) → Mono f → Dec (Factors f g)
through-mono? f g mono = factor? f g (reflects f mono)
