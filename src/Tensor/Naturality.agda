{-# OPTIONS --safe --without-K #-}
-- Naturality of the local action under coefficient homomorphisms.
-- A semiring homomorphism f : R → S (given by its function, congruence,
-- and preservation of 0, +, *) commutes with `act`:
--   map f (act As T) ≈ act (map f As) (map f T).
-- The proof is by induction on the matrix family, after
-- `sum-map : f (Σ x_i) ≈ Σ f(x_i)`.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.Naturality {c ℓ c′ ℓ′}
  (R : CommutativeSemiring c ℓ) (S : CommutativeSemiring c′ ℓ′) where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
import Tensor.Finite R as TR
import Tensor.Finite S as TS
open import Data.Nat.Base using (suc; zero)
open import Data.List.Base using (_∷_; [])
open CommutativeSemiring S using (_≈_; _+_; _*_; 0#; trans; sym; refl; *-cong; +-cong) renaming (Carrier to B)
open import Relation.Binary.Reasoning.Setoid (CommutativeSemiring.setoid S)
import Matrix.Base (CommutativeSemiring.semiring R) as MR
import Matrix.Base (CommutativeSemiring.semiring S) as MS

module _ (f : CommutativeSemiring.Carrier R → B)
         (f-cong : ∀ {x y} → CommutativeSemiring._≈_ R x y → f x ≈ f y)
         (f-0 : f (CommutativeSemiring.0# R) ≈ 0#)
         (f-+ : ∀ x y → f (CommutativeSemiring._+_ R x y) ≈ f x + f y)
         (f-* : ∀ x y → f (CommutativeSemiring._*_ R x y) ≈ f x * f y) where

  sum-map : ∀ {n} (g : Fin n → CommutativeSemiring.Carrier R) →
    f (MR.sum g) ≈ MS.sum (λ i → f (g i))
  sum-map {zero}  g = f-0
  sum-map {suc n} g = trans (f-+ _ _) (+-cong refl (sum-map (λ i → g (Fin.suc i))))
    where import Data.Fin.Base as Fin

  map-matrix : ∀ {m n} → MR.Matrix m n → MS.Matrix m n
  map-matrix A i j = f (A i j)

  map-maps : ∀ {es ds} → TR.Maps es ds → TS.Maps es ds
  map-maps TR.[]       = TS.[]
  map-maps (A TR.∷ As) = map-matrix A TS.∷ map-maps As

  map-tensor : ∀ {ds} → TR.Tensor ds → TS.Tensor ds
  map-tensor T i = f (T i)

  act-map : ∀ {es ds} (As : TR.Maps es ds) (T : TR.Tensor ds) →
    map-tensor (TR.act As T) TS.≈ᵗ TS.act (map-maps As) (map-tensor T)
  act-map TR.[]       T tt = refl
  act-map (TR._∷_ {d = d} A As) T (j , js) = begin
    f (MR.sum {d} (λ i → CommutativeSemiring._*_ R (A j i) (TR.act As (TR.tail-at T i) js)))
      ≈⟨ sum-map {d} _ ⟩
    MS.sum {d} (λ i → f (CommutativeSemiring._*_ R (A j i) (TR.act As (TR.tail-at T i) js)))
      ≈⟨ MS.sum-cong-≋ {d} (λ i → trans (f-* _ _) (*-cong refl (act-map As (TR.tail-at T i) js))) ⟩
    MS.sum {d} (λ i → f (A j i) * TS.act (map-maps As) (TS.tail-at (map-tensor T) i) js) ∎
