{-# OPTIONS --safe --without-K #-}
-- Relative rank factorization of a linear map M : V → A modulo a span W.
--
-- A factorization M = PQ + N consists of rows q_s (functionals on V), dual vectors z_s in V
-- with q_s(z_t) = δ_st (a biorthogonal system, which is the constructive form of
-- "the rows are independent"), and columns P_s in A, such that M v − Σ q_s(v) P_s lies in
-- Span W for every v. Evaluating at the dual vector z_s gives M z_s ≈ P_s modulo Span W
-- (`column-mod-span`). This is the step of the column-flushing argument that turns
-- "the flushed columns M(u_t) span" into "the columns P_s lie in the span".
-- The size hypothesis |F| > R plays no role here.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (_⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.RelativeFactorization {c ℓ m ℓm a ℓa} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) m ℓm)
  (A : LeftModule (CommutativeRing.ring R) a ℓa)
  (let module K = CommutativeRing R)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R renaming (setoid to Ksetoid)
open LeftModule V renaming (Carrierᴹ to Vec)
private module Am = LeftModule A
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Arithmetic.BiorthogonalExtension R V inv

-- Closure of a predicate on A under 0, +, scalar multiples and ≈ᴹ.
data SpanA (G : Am.Carrierᴹ → Set (a ⊔ ℓa ⊔ c ⊔ m ⊔ ℓm)) : Am.Carrierᴹ → Set (a ⊔ ℓa ⊔ c ⊔ m ⊔ ℓm) where
  gen : ∀ {x} → G x → SpanA G x
  span≈ : ∀ {x y} → x Am.≈ᴹ y → SpanA G x → SpanA G y

-- A row q, its dual vector z and its column P.
Row : Set _
Row = Fun × Vec × Am.Carrierᴹ

functionals : List Row → List Pair
functionals = map (λ t → proj₁ t , proj₁ (proj₂ t))

-- Σ q_s(v) P_s
sumP : List Row → Vec → Am.Carrierᴹ
sumP [] v = Am.0ᴹ
sumP ((q , _ , P) ∷ T) v = q v Am.*ₗ P Am.+ᴹ sumP T v

sumP-vanish : ∀ {T : List Row} {z : Vec} → All (λ t → proj₁ t z ≈ 0#) T → sumP T z Am.≈ᴹ Am.0ᴹ
sumP-vanish [] = Am.≈ᴹ-refl
sumP-vanish {(q , _ , P) ∷ T} (e ∷ es) =
  Am.≈ᴹ-trans (Am.+ᴹ-cong (Am.≈ᴹ-trans (Am.*ₗ-cong e Am.≈ᴹ-refl) (Am.*ₗ-zeroˡ P)) (sumP-vanish es))
              (Am.+ᴹ-identityˡ Am.0ᴹ)

-- Evaluating at the newest dual vector returns its column.
sumP-head : ∀ {q : Fun} {z : Vec} {P : Am.Carrierᴹ} {T : List Row} → q z ≈ 1# → All (λ t → proj₁ t z ≈ 0#) T → sumP ((q , z , P) ∷ T) z Am.≈ᴹ P
sumP-head {q} {z} {P} {T} qz zs =
  Am.≈ᴹ-trans (Am.+ᴹ-cong (Am.≈ᴹ-trans (Am.*ₗ-cong qz Am.≈ᴹ-refl) (Am.*ₗ-identityˡ P)) (sumP-vanish zs))
              (Am.+ᴹ-identityʳ P)

-- The functionals of a biorthogonal system annihilate the newest dual vector.
cross-vanish : ∀ (T : List Row) (q : Fun) (z : Vec) → All (λ p → q (proj₂ p) ≈ 0# × proj₁ p z ≈ 0#) (functionals T) →
               All (λ t → proj₁ t z ≈ 0#) T
cross-vanish [] q z [] = []
cross-vanish (_ ∷ T) q z ((_ , e) ∷ es) = e ∷ cross-vanish T q z es

-- M = PQ + N modulo Span W.
record RelFactor (M : Vec → Am.Carrierᴹ) (W : Am.Carrierᴹ → Set (a ⊔ ℓa ⊔ c ⊔ m ⊔ ℓm)) : Set (c ⊔ ℓ ⊔ m ⊔ ℓm ⊔ a ⊔ ℓa) where
  field
    rows : List Row
    independent : Bio (functionals rows)
    linear : LinAll (functionals rows)
    remainder : ∀ v → SpanA W (M v Am.+ᴹ (- 1#) Am.*ₗ sumP rows v)

-- At the newest dual vector z, M z − P lies in Span W.
column-mod-span : ∀ {M : Vec → Am.Carrierᴹ} {W} {q : Fun} {z : Vec} {P : Am.Carrierᴹ} {T : List Row} → q z ≈ 1# →
  All (λ p → q (proj₂ p) ≈ 0# × proj₁ p z ≈ 0#) (functionals T) →
  (∀ v → SpanA W (M v Am.+ᴹ (- 1#) Am.*ₗ sumP ((q , z , P) ∷ T) v)) →
  SpanA W (M z Am.+ᴹ (- 1#) Am.*ₗ P)
column-mod-span {M} {W} {q} {z} {P} {T} qz cr rem =
  span≈ (Am.+ᴹ-congˡ (Am.*ₗ-cong refl (sumP-head {q} {z} {P} {T} qz (cross-vanish T q z cr)))) (rem z)
