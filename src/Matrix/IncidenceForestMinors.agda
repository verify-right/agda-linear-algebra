{-# OPTIONS --safe --without-K #-}
-- Forests have totally unimodular unoriented incidence matrices.
--
-- If leaf-elimination (`Matrix.IncidenceForest`) reduces the full edge set to the empty graph, the graph is
-- bipartite and every minor of its unoriented incidence matrix is 0 or ±1 (`Matrix.IncidenceUnoriented`).
-- `forest-or-core` decides, for every graph, between such a peeling and a `Core`: a nonempty subgraph in which
-- every edge is a loop or has another edge at both ends (a subgraph of minimum degree 2, which contains a
-- cycle; an explicit cycle is not constructed).
-- The unoriented triangle (`Matrix.IncidenceUnoriented.triangle-det`) has no peeling and determinant 2.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
module Matrix.IncidenceForestMinors {m n : ℕ} (src dst : Fin n → Fin m) where

open import Data.Vec.Base using (replicate)
open import Data.Vec.Properties using (lookup-replicate)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Integer.Base using (ℤ)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)
open import Matrix.IncidenceForest src dst
open import Matrix.IncidenceUnoriented using (unoriented; unoriented-minors)
open import Matrix.IncidenceMinors using (Small; Injection)
import Matrix.Determinant +-*-commutativeRing as DetZ

All : Alive
All = replicate n true

-- Peel the whole graph: it is a forest, or it contains a core.
forest-or-core : Σ Alive λ b → PeelTo All b × (Empty b ⊎ Core b)
forest-or-core = peel All

-- A forest has unoriented incidence minors 0 or ±1.
forest-minors : ∀ {b} → PeelTo All b → Empty b →
  ∀ {k} (v : Fin k → Fin m) → Injection v → (e : Fin k → Fin n) →
  Small (DetZ.det (λ i j → unoriented src dst (v i) (e j)))
forest-minors p z = let side , ok = forest-colouring p z in
  λ v iv e → unoriented-minors side src dst (λ e′ → ok e′ (lookup-replicate e′ true)) v iv e
