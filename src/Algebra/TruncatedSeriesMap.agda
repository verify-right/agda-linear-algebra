{-# OPTIONS --safe --without-K #-}
-- Linearity of the coordinates of `Algebra.TruncatedSeriesLength` over finite sums.
--
-- `coord-Σ`: the coordinates of a sum of columns are the sums of their coordinates (`coeff-Σ` is the underlying fact for
-- series). With `coord-⊗` this gives the coordinates of any K-linear combination of columns, the first step toward the
-- K-matrix of a module map between presented modules over R = K[X]/(Xⁿ).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (∃; _,_)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.TruncatedSeriesMap {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (n : ℕ) where

open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Base as Fin
import Polynomial.ListRing K as B
open import Polynomial.ListTruncated K using (_≈[_]_; low; agree)
open import Algebra.TruncatedSeriesSmith K zero? inv n using (R)
open import Matrix.Base (CommutativeRing.semiring R)
import Data.Nat.Properties as NP
open import Data.Fin.Properties using (toℕ<n)
open import Data.Product.Base using (_,_)
open import Algebra.SmithShape R using (Result)
open import Matrix.Equivalence R using (left-factor)
open import Polynomial.TruncatedChain K zero? inv using (val≤)
open import Algebra.TruncatedSeriesSmith K zero? inv n using (smith)
open import Algebra.TruncatedSeriesLength K zero? inv n using (coord)
open CommutativeRing K using () renaming (Carrier to Scalar; _≈_ to _≈ᴷ_; _+_ to _+ᴷ_; 0# to 0ᴷ; refl to reflᴷ; trans to transᴷ)
open CommutativeRing R using (_*_) renaming (_≈_ to _≈ᴿ_)

-- Coefficients of a finite sum of series.
sumᴷ : ∀ s → (Fin s → Scalar) → Scalar
sumᴷ ℕ.zero g = 0ᴷ
sumᴷ (ℕ.suc s) g = g Fin.zero +ᴷ sumᴷ s (λ t → g (Fin.suc t))

coeff-Σ : ∀ s (f : Fin s → B.Poly) k → B.coeff (sum {s} f) k ≈ᴷ sumᴷ s (λ t → B.coeff (f t) k)
coeff-Σ ℕ.zero f k = reflᴷ
coeff-Σ (ℕ.suc s) f k = transᴷ (B.coeff-+ (f Fin.zero) (sum {s} (λ t → f (Fin.suc t))) k) (CommutativeRing.+-cong K reflᴷ (coeff-Σ s (λ t → f (Fin.suc t)) k))

-- Sum of a family of columns.
colsum : ∀ {m s} → (Fin s → Matrix m 1) → Matrix m 1
colsum {s = s} f i j = sum {s} (λ t → f t i j)

mul-colsum : ∀ {p m s} (U : Matrix p m) (f : Fin s → Matrix m 1) → U · colsum f ≋ colsum (λ t → U · f t)
mul-colsum {m = m} {s} U f i j = CommutativeRing.trans R
  (sum-cong-≋ {m} (λ l → *-distribˡ-sum {s} (U i l) (λ t → f t l j)))
  (∑-comm {m} {s} (λ l t → U i l * f t l j))

coord-Σ : ∀ {m k s} (M : Matrix m k) (f : Fin s → Matrix m 1) j →
  coord M (colsum f) j ≈ᴷ sumᴷ s (λ t → coord M (f t) j)
coord-Σ M f (i , κ) = transᴷ
  (low (mul-colsum (left-factor (Result.equivalent (smith M))) f i Fin.zero) (toℕ κ) (NP.<-≤-trans (toℕ<n κ) (val≤ n _)))
  (coeff-Σ _ (λ t → ((left-factor (Result.equivalent (smith M)) · f t) i Fin.zero)) (toℕ κ))
