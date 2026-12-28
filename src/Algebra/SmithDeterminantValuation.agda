{-# OPTIONS --safe --without-K #-}
-- Determinant and Smith pivots: for a square matrix A with Smith form D = U·A·V (U, V invertible),
-- det A and the product d₀⋯d_{n−1} of the pivots are associates, so for a uniformizer π
--   v_π(det A) = v_π(d₀) + ⋯ + v_π(d_{n−1}).
-- With `Algebra.SmithLocalLength` this is the π-adic length of coker A, the cokernel of a square
-- matrix with nonzero determinant. The proof multiplies the certificate by `det-mul`, reads det D off
-- the diagonal (`Algebra.SmithEntries.smith-entry`), and uses that determinants of invertible matrices
-- are units.
-- Reference: S. Lang, Algebra, rev. 3rd ed., Ch. III §7 and Ch. XIII §4.
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
module Algebra.SmithDeterminantValuation {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_)
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_; yes; no)
open import Data.Empty using (⊥-elim)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (dec-true; dec-false)
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Solver.CommutativeMonoid as CM
open import Algebra.Properties.CommutativeMonoid using ()
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; I; _≋_)
open import Matrix.Equivalence R using (Equivalent; Invertible; left-factor; right-factor; left-invertible; right-invertible; certificate)
open Invertible
open import Matrix.Determinant R using (det; det-mul; det-cong; det-identity)
open import Matrix.Determinant.Triangular R using (prod; prod-cong; upper)
import Algebra.EuclideanSmith R E M as S
import Algebra.SmithShape R as SS
open import Algebra.SmithDivisors R using (factor; product)
open import Algebra.SmithEntries R using (δ; smith-entry)
open import Algebra.UniformizerValuation R using (Uniformizer; valuation)
open import Algebra.SmithLocalExponents R using (vsum; product-nz; valuation-product; exponent-assoc)

private variable n : ℕ

-- prod over Fin n of g(i) is the n-fold `product`.
prod-product : ∀ n (g : ℕ → Carrier) → prod {n} (λ i → g (toℕ i)) ≈ product g n
prod-product zero g = refl
prod-product (suc n) g = *-congˡ (prod-product n (λ i → g (suc i)))

δ-diag : (i : Fin n) → δ i i ≈ 1#
δ-diag i = P.subst (λ b → (if b then 1# else 0#) ≈ 1#) (P.sym (dec-true (toℕ i NP.≟ toℕ i) P.refl)) refl

δ-below : (i j : Fin n) → toℕ j < toℕ i → δ i j ≈ 0#
δ-below i j lt = P.subst (λ b → (if b then 1# else 0#) ≈ 0#)
  (P.sym (dec-false (toℕ i NP.≟ toℕ j) (λ p → NP.<⇒≢ lt (P.sym p)))) refl

-- det D is the product of the pivots.
det-smith : {A : Matrix n n} (s : SS.Smith A) → det A ≈ product (factor s) n
det-smith {n = n} {A} s = trans
  (upper A (λ i j lt → trans (smith-entry s i j) (trans (*-congˡ (δ-below i j lt)) (zeroʳ _))))
  (trans (prod-cong (λ i → trans (smith-entry s i i) (trans (*-congˡ (δ-diag i)) (*-identityʳ _))))
    (prod-product n (factor s)))

-- Determinants of invertible matrices are units.
det-unit : {U : Matrix n n} (u : Invertible U) → det (inverse u) * det U ≈ 1#
det-unit {n = n} {U = U} u = trans (sym (det-mul (inverse u) U)) (trans (det-cong (left u)) (det-identity n))

-- If P = (u a) v with u and v invertible, then a and P are associates. The scalars are variables here, so that Agda
-- never unfolds the determinants below.
associates : ∀ {a P u v u′ v′} → P ≈ (u * a) * v → u′ * u ≈ 1# → v * v′ ≈ 1# → (a SS.∥ P) × (P SS.∥ a)
associates {a} {P} {u} {v} {u′} {v′} P≈ u′u vv′ = (u * v , trans P≈ (trans (*-congʳ (*-comm u a)) (*-assoc a u v))) ,
  (u′ * v′ , sym (begin
    P * (u′ * v′)              ≈⟨ *-congʳ P≈ ⟩
    ((u * a) * v) * (u′ * v′)  ≈⟨ solve 5 (λ a b c d f → ((b ⊕ c) ⊕ d) ⊕ (a ⊕ f) ⊜ ((a ⊕ b) ⊕ c) ⊕ (d ⊕ f)) refl u′ u a v v′ ⟩
    ((u′ * u) * a) * (v * v′)  ≈⟨ *-cong (*-congʳ u′u) vv′ ⟩
    (1# * a) * 1#              ≈⟨ trans (*-identityʳ _) (*-identityˡ a) ⟩
    a                          ∎))
  where open CM (CommutativeRing.*-commutativeMonoid R) using (solve; _⊕_; _⊜_)

-- det A and the product of the Smith pivots are associates.
det-associate : {A : Matrix n n} (r : S.Result A) →
  let s = S.Result.normal r ; P = product (factor s) n ; e = S.Result.equivalent r
  in (det A SS.∥ P) × (P SS.∥ det A)
det-associate {n = n} {A} r = associates
  (trans (sym (det-smith (S.Result.normal r))) (trans (sym (det-cong (certificate e))) (trans (det-mul (U · A) V) (*-congʳ (det-mul U A)))))
  (det-unit (left-invertible e)) (trans (*-comm (det V) (det (inverse (right-invertible e)))) (det-unit (right-invertible e)))
  where
  e = S.Result.equivalent r
  U = left-factor e
  V = right-factor e

-- A multiple of zero is zero.
∥-zero : ∀ {a b} → a SS.∥ b → a ≈ 0# → b ≈ 0#
∥-zero (x , b≈ax) a≈0 = trans b≈ax (trans (*-congʳ a≈0) (zeroˡ x))

-- Nonzero pivots give a nonzero determinant.
det-nz : (U : Uniformizer) {A : Matrix n n} (r : S.Result A)
  (nz : ∀ i → i < n → ¬ (factor (S.Result.normal r) i ≈ 0#)) → ¬ (det A ≈ 0#)
det-nz {n = n} U {A} r nz z = product-nz U (factor (S.Result.normal r)) n nz (∥-zero (proj₁ (det-associate r)) z)

-- v_π(det A) = v_π(d₀) + ⋯ + v_π(d_{n−1}).
det-valuation : (U : Uniformizer) {A : Matrix n n} (r : S.Result A)
  (nz : ∀ i → i < n → ¬ (factor (S.Result.normal r) i ≈ 0#)) →
  valuation U (det A) (det-nz U r nz) P.≡ vsum U (factor (S.Result.normal r)) n nz
det-valuation {n = n} U {A} r nz = P.trans
  (exponent-assoc U {det A} {product (factor (S.Result.normal r)) n} (det-nz U r nz) (product-nz U (factor (S.Result.normal r)) n nz)
    (proj₁ (det-associate r)) (proj₂ (det-associate r)))
  (valuation-product U (factor (S.Result.normal r)) n nz)

-- A vanishing pivot among the first n forces det A = 0.
zero-pivot : ∀ n (g : ℕ → Carrier) i → i < n → g i ≈ 0# → product g n ≈ 0#
zero-pivot (suc n) g zero lt z = trans (*-congʳ z) (zeroˡ _)
zero-pivot (suc n) g (suc i) (ℕ.s≤s lt) z = trans (*-congˡ (zero-pivot n (λ k → g (suc k)) i lt z)) (zeroʳ _)

-- det A ≠ 0 forces the first n pivots to be nonzero.
det-pivots-nz : {A : Matrix n n} (r : S.Result A) → ¬ det A ≈ 0# →
  ∀ i → i < n → ¬ (factor (S.Result.normal r) i ≈ 0#)
det-pivots-nz {n = n} {A} r d≢0 i lt z =
  d≢0 (∥-zero (proj₂ (det-associate r)) (zero-pivot n (factor (S.Result.normal r)) i lt z))
