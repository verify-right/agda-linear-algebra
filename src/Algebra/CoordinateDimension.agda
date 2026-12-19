{-# OPTIONS --safe --without-K #-}
-- Two systems of K-coordinates for the same quotient have the same length.
--
-- A `Sys rel ℓ` is a K-linear isomorphism from the quotient of Col m by the relation `rel` onto K^ℓ: coordinates `c`
-- with c v = c w ⇔ rel v w, additive, homogeneous, and onto. If `rel` has systems of lengths ℓ₁ and ℓ₂ then ℓ₁ = ℓ₂
-- (`dimension-unique`): the matrix of the identity from one system to the other, with `Matrix.ExactBound.exact-bound` for the sequence
-- K^ℓ₁ → K^ℓ₂ → 0, bounds ℓ₂ ≤ ℓ₁, and symmetrically ℓ₁ ≤ ℓ₂. Invariance of dimension over a general field.
-- Reference: S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3, Theorem 3.1 and Corollary.
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.CoordinateDimension {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K)))
  (n : ℕ) where

open import Level using (_⊔_)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
import Polynomial.ListRing K as B
open import Algebra.TruncatedSeriesSmith K zero? inv n using (R)
open import Matrix.Base (CommutativeRing.semiring R)
open import Matrix.QuotientRelation R using (Col; _⊞_)
import Matrix.Base (CommutativeRing.semiring K) as KB
import Matrix.ExactBound K zero? inv nz1 as EB
open import Algebra.TruncatedSeriesMap K zero? inv n using (colsum; _⊙_; δ; sumᴷ; sumᴷ-cong; sumᴷ-zero; sumᴷ-δ)
open CommutativeRing K using () renaming (Carrier to Scalar; _≈_ to _≈ᴷ_; _+_ to _+ᴷ_; _*_ to _*ᴷ_; 0# to 0ᴷ; refl to reflᴷ; trans to transᴷ; sym to symᴷ; +-cong to +ᴷ-cong; *-cong to *ᴷ-cong)
open import Ring.IntegerSolver K using () renaming (solve to solveᴷ; _:=_ to _:=ᴷ_; _:+_ to _:+ᴷ_; :-_ to :-ᴷ_)

record Sys {m} (rel : Col m → Col m → Set (c ⊔ ℓ)) (len : ℕ) : Set (c ⊔ ℓ) where
  field
    coord : Col m → Fin len → Scalar
    rel-≋ : ∀ {v w} → v ≋ w → rel v w
    iff⇒ : ∀ {v w} → rel v w → ∀ s → coord v s ≈ᴷ coord w s
    iff⇐ : ∀ {v w} → (∀ s → coord v s ≈ᴷ coord w s) → rel v w
    add : ∀ v w s → coord (v ⊞ w) s ≈ᴷ (coord v s +ᴷ coord w s)
    hom : ∀ v a s → coord (v ⊙ a) s ≈ᴷ (a *ᴷ coord v s)
    onto : ∀ (y : Fin len → Scalar) → ∃ λ v → ∀ s → coord v s ≈ᴷ y s

-- the library sum over Fin agrees with the recursion `sumᴷ`
sumᴷ≈sum : ∀ s (f : Fin s → Scalar) → sumᴷ s f ≈ᴷ KB.sum {s} f
sumᴷ≈sum ℕ.zero f = reflᴷ
sumᴷ≈sum (ℕ.suc s) f = +ᴷ-cong reflᴷ (sumᴷ≈sum s (λ i → f (Fin.suc i)))

module Derived {m} {rel : Col m → Col m → Set (c ⊔ ℓ)} {len} (S : Sys rel len) where
  open Sys S

  -- the zero column has zero coordinates: c + c = c
  coord-O : ∀ s → coord O s ≈ᴷ 0ᴷ
  coord-O s = transᴷ (solveᴷ 1 (λ x → x :=ᴷ (x :+ᴷ x) :+ᴷ (:-ᴷ x)) reflᴷ c₀)
    (transᴷ (+ᴷ-cong cc reflᴷ) (CommutativeRing.-‿inverseʳ K c₀))
    where
    c₀ = coord O s
    cc : (c₀ +ᴷ c₀) ≈ᴷ c₀
    cc = transᴷ (symᴷ (add O O s)) (iff⇒ {O ⊞ O} {O} (rel-≋ (λ i j → CommutativeRing.+-identityˡ R _)) s)

  coord-colsum : ∀ {t} (f : Fin t → Col m) s → coord (colsum f) s ≈ᴷ sumᴷ t (λ r → coord (f r) s)
  coord-colsum {ℕ.zero} f s = transᴷ (iff⇒ {colsum f} {O} (rel-≋ (λ i j → CommutativeRing.refl R)) s) (coord-O s)
  coord-colsum {ℕ.suc t} f s = transᴷ (iff⇒ {colsum f} {f Fin.zero ⊞ colsum (λ r → f (Fin.suc r))} (rel-≋ (λ i j → CommutativeRing.refl R)) s)
    (transᴷ (add (f Fin.zero) (colsum (λ r → f (Fin.suc r))) s) (+ᴷ-cong reflᴷ (coord-colsum (λ r → f (Fin.suc r)) s)))

  basis : Fin len → Col m
  basis s = proj₁ (onto (δ s))

  basis-coord : ∀ s t → coord (basis s) t ≈ᴷ δ s t
  basis-coord s = proj₂ (onto (δ s))

  expand : ∀ v → rel v (colsum (λ s → basis s ⊙ coord v s))
  expand v = iff⇐ λ t → symᴷ (transᴷ (coord-colsum (λ s → basis s ⊙ coord v s) t)
    (transᴷ (sumᴷ-cong _ (λ s → transᴷ (hom (basis s) (coord v s) t) (*ᴷ-cong reflᴷ (basis-coord s t))))
      (sumᴷ-δ (coord v) t)))

import Data.Nat.Properties as NP
import Relation.Binary.PropositionalEquality as P

-- ℓ₂ ≤ ℓ₁: the matrix of the identity from the first system to the second.
dimension-≤ : ∀ {m} {rel : Col m → Col m → Set (c ⊔ ℓ)} {ℓ₁ ℓ₂} → Sys rel ℓ₁ → Sys rel ℓ₂ → ℓ₂ ℕ.≤ ℓ₁
dimension-≤ {rel = rel} {ℓ₁} {ℓ₂} S₁ S₂ = NP.≤-trans (EB.exact-bound F G exactFG) (NP.≤-reflexive (NP.+-identityʳ ℓ₁))
  where
  module C₁ = Sys S₁
  module C₂ = Sys S₂
  module D₁ = Derived S₁
  module D₂ = Derived S₂
  F : Fin ℓ₁ → Fin ℓ₂ → Scalar
  F s t = C₂.coord (D₁.basis s) t
  G : Fin ℓ₂ → Fin 0 → Scalar
  G _ ()
  expand₂ : ∀ v t → C₂.coord v t ≈ᴷ sumᴷ ℓ₁ (λ s → C₁.coord v s *ᴷ F s t)
  expand₂ v t = transᴷ (C₂.iff⇒ (D₁.expand v) t)
    (transᴷ (D₂.coord-colsum (λ s → D₁.basis s ⊙ C₁.coord v s) t)
      (sumᴷ-cong _ (λ s → C₂.hom (D₁.basis s) (C₁.coord v s) t)))
  exactFG : EB.Exact F G
  exactFG x _ with C₂.onto x
  ... | v , hv = C₁.coord v , λ t → transᴷ (symᴷ (hv t)) (transᴷ (expand₂ v t) (sumᴷ≈sum ℓ₁ (λ s → C₁.coord v s *ᴷ F s t)))

dimension-unique : ∀ {m} {rel : Col m → Col m → Set (c ⊔ ℓ)} {ℓ₁ ℓ₂} → Sys rel ℓ₁ → Sys rel ℓ₂ → ℓ₁ P.≡ ℓ₂
dimension-unique S₁ S₂ = NP.≤-antisym (dimension-≤ S₂ S₁) (dimension-≤ S₁ S₂)
