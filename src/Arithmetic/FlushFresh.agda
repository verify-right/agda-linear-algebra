{-# OPTIONS --safe --without-K #-}
-- Freshness is reflected by linear maps.
--
-- A vector u is fresh for a generating set G if u is not in the span of G. If φ is linear and φ u is fresh for the
-- images of G, then u is fresh for G: a relation u = Σ aₖ gₖ would give φ u = Σ aₖ φ gₖ (`span-map`). In particular, for
-- the empty prefix, φ u ≠ 0 implies u ≠ 0. The greedy flush uses this to show that a column whose image under an
-- active block's map is fresh is itself fresh, so the identity functional is needed only at steps with no active block.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (0ℓ; Lift; lift; lower; _⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.FlushFresh {c ℓ ℓm ℓa} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) 0ℓ ℓm)
  (A : LeftModule (CommutativeRing.ring R) 0ℓ ℓa)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#)
  (1≢0 : ¬ (K.1# K.≈ K.0#))
  (S : Set) (ι : S → K.Carrier) where

open LeftModule V renaming (Carrierᴹ to Vec)
private module Am = LeftModule A
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Arithmetic.FlushState R V inv as FV
import Arithmetic.FlushState R A inv as FA
import Arithmetic.GreedyFlushSpan R V A _≟_ inv 1≢0 S ι as GF
open GF using (LinMap)

-- Freshness against an arbitrary generating predicate.
image-fresh→fresh : ∀ {M} → LinMap M → ∀ {g} {G : Vec → Set g} {u} →
  ¬ FA.Span (λ y → Σ Vec λ x → G x × y Am.≈ᴹ M x) (M u) → ¬ FV.Span G u
image-fresh→fresh lm nf s = nf (GF.span-map lm s)

-- Freshness against a list of columns, with generators compared up to ≈ᴹ.
Mem : List Vec → Vec → Set _
Mem ls x = Any (λ y → x ≈ᴹ y) ls

-- lifted so that it lives at the level of the image generators
MemA : List Am.Carrierᴹ → Am.Carrierᴹ → Set (ℓm ⊔ ℓa)
MemA ls y = Lift ℓm (Any (λ z → y Am.≈ᴹ z) ls)

private
  image-mem : ∀ {M} → LinMap M → ∀ {us y} → (Σ Vec λ x → Mem us x × y Am.≈ᴹ M x) → MemA (map M us) y
  image-mem {M} lm {u ∷ us} (x , here e , ye) = lift (here (Am.≈ᴹ-trans ye (LinMap.m-cong lm e)))
  image-mem {M} lm {u ∷ us} (x , there m , ye) = lift (there (lower (image-mem lm (x , m , ye))))

-- Sequence form: φ u outside the span of φ u₁,…,φ u_k implies u outside the span of u₁,…,u_k.
image-fresh→fresh-list : ∀ {M} → LinMap M → ∀ {us u} →
  ¬ FA.Span (MemA (map M us)) (M u) → ¬ FV.Span (Mem us) u
image-fresh→fresh-list lm nf = image-fresh→fresh lm (λ s → nf (FA.Span-mono (image-mem lm) s))

-- Empty prefix: a nonzero image forces a nonzero vector (the span of [] is {x | x ≈ 0}).
image-nonzero→nonzero : ∀ {M} → LinMap M → ∀ {u} → ¬ FA.Span (MemA []) (M u) → ¬ FV.Span (Mem []) u
image-nonzero→nonzero lm = image-fresh→fresh-list lm {[]}
