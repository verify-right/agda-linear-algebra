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

------------------------------------------------------------------------
-- Coordinates indexed by Fin (length M).

open import Algebra.TruncatedSeriesLength K zero? inv n using (length; from-index; to-index; index≃; coord-⇒; coord-⇐; coord-onto; coord-+; coord-⊗)
open import Matrix.QuotientRelation R using (Cong; _⊞_)
import Relation.Binary.PropositionalEquality as P
open import Data.Product.Base using (proj₁; proj₂)

coordF : ∀ {m k} (M : Matrix m k) → Matrix m 1 → Fin (length M) → Scalar
coordF M v s = coord M v (to-index M s)

coordF-⇒ : ∀ {m k} (M : Matrix m k) {v w} → Cong M v w → ∀ s → coordF M v s ≈ᴷ coordF M w s
coordF-⇒ M c s = coord-⇒ M c (to-index M s)

coordF-⇐ : ∀ {m k} (M : Matrix m k) {v w} → (∀ s → coordF M v s ≈ᴷ coordF M w s) → Cong M v w
coordF-⇐ M {v} {w} h = coord-⇐ M {v} {w} (λ j → P.subst (λ t → coord M v t ≈ᴷ coord M w t) (proj₁ (index≃ M) j) (h (from-index M j)))

coordF-onto : ∀ {m k} (M : Matrix m k) (y : Fin (length M) → Scalar) → ∃ λ v → ∀ s → coordF M v s ≈ᴷ y s
coordF-onto M y with coord-onto M (λ j → y (from-index M j))
... | v , h = v , λ s → transᴷ (h (to-index M s)) (P.subst (λ t → y (from-index M (to-index M s)) ≈ᴷ y t) (proj₂ (index≃ M) s) reflᴷ)

coordF-Σ : ∀ {m k s} (M : Matrix m k) (f : Fin s → Matrix m 1) t → coordF M (colsum f) t ≈ᴷ sumᴷ s (λ r → coordF M (f r) t)
coordF-Σ M f t = coord-Σ M f (to-index M t)

-- The Kronecker delta on Fin n.
δ : ∀ {n} → Fin n → Fin n → Scalar
δ Fin.zero Fin.zero = CommutativeRing.1# K
δ Fin.zero (Fin.suc t) = 0ᴷ
δ (Fin.suc s) Fin.zero = 0ᴷ
δ (Fin.suc s) (Fin.suc t) = δ s t

sumᴷ-cong : ∀ s {f g : Fin s → Scalar} → (∀ i → f i ≈ᴷ g i) → sumᴷ s f ≈ᴷ sumᴷ s g
sumᴷ-cong ℕ.zero e = reflᴷ
sumᴷ-cong (ℕ.suc s) e = CommutativeRing.+-cong K (e Fin.zero) (sumᴷ-cong s (λ i → e (Fin.suc i)))

sumᴷ-zero : ∀ s (f : Fin s → Scalar) → (∀ i → f i ≈ᴷ 0ᴷ) → sumᴷ s f ≈ᴷ 0ᴷ
sumᴷ-zero ℕ.zero f z = reflᴷ
sumᴷ-zero (ℕ.suc s) f z = transᴷ (CommutativeRing.+-cong K (z Fin.zero) (sumᴷ-zero s (λ i → f (Fin.suc i)) (λ i → z (Fin.suc i))))
  (CommutativeRing.+-identityˡ K 0ᴷ)

-- Σₛ cₛ·δₛₜ = cₜ
sumᴷ-δ : ∀ {n} (c : Fin n → Scalar) (t : Fin n) → sumᴷ n (λ s → CommutativeRing._*_ K (c s) (δ s t)) ≈ᴷ c t
sumᴷ-δ {ℕ.suc n} c Fin.zero = transᴷ
  (CommutativeRing.+-cong K (CommutativeRing.*-identityʳ K (c Fin.zero))
    (sumᴷ-zero n _ (λ i → CommutativeRing.zeroʳ K (c (Fin.suc i)))))
  (CommutativeRing.+-identityʳ K (c Fin.zero))
sumᴷ-δ {ℕ.suc n} c (Fin.suc t) = transᴷ
  (CommutativeRing.+-cong K (CommutativeRing.zeroʳ K (c Fin.zero)) (sumᴷ-δ (λ s → c (Fin.suc s)) t))
  (CommutativeRing.+-identityˡ K (c (Fin.suc t)))

------------------------------------------------------------------------
-- Basis columns, expansion, and the K-matrix of a module map.

infixl 7 _⊙_
_⊙_ : ∀ {m} → Matrix m 1 → Scalar → Matrix m 1
(v ⊙ c) i j = v i j * B.const c

mul-⊙ : ∀ {p m} (Φ : Matrix p m) (v : Matrix m 1) c → Φ · (v ⊙ c) ≋ (Φ · v) ⊙ c
mul-⊙ {m = m} Φ v c i Fin.zero = CommutativeRing.trans R
  (sum-cong-≋ {m} (λ l → CommutativeRing.sym R (CommutativeRing.*-assoc R (Φ i l) (v l Fin.zero) (B.const c))))
  (CommutativeRing.sym R (*-distribʳ-sum {m} (B.const c) (λ l → Φ i l * v l Fin.zero)))

coordF-⊙ : ∀ {m k} (M : Matrix m k) (v : Matrix m 1) c t → coordF M (v ⊙ c) t ≈ᴷ (CommutativeRing._*_ K c (coordF M v t))
coordF-⊙ M v c t = coord-⊗ M v c (to-index M t)

basis : ∀ {m k} (M : Matrix m k) → Fin (length M) → Matrix m 1
basis M s = proj₁ (coordF-onto M (δ s))

basis-coord : ∀ {m k} (M : Matrix m k) s t → coordF M (basis M s) t ≈ᴷ δ s t
basis-coord M s = proj₂ (coordF-onto M (δ s))

-- Every column is congruent to the combination of the basis columns with its own coordinates.
expand-basis : ∀ {m k} (M : Matrix m k) (v : Matrix m 1) → Cong M v (colsum (λ s → basis M s ⊙ coordF M v s))
expand-basis M v = coordF-⇐ M λ t → CommutativeRing.sym K (transᴷ (coordF-Σ M (λ s → basis M s ⊙ coordF M v s) t)
  (transᴷ (sumᴷ-cong _ (λ s → transᴷ (coordF-⊙ M (basis M s) (coordF M v s) t)
      (CommutativeRing.*-cong K reflᴷ (basis-coord M s t))))
    (sumᴷ-δ (coordF M v) t)))

open import Matrix.QuotientRelation R using (cong-left; cong-right; cong-resp)

-- Equal columns are congruent.
cong-≋ : ∀ {m k} (M : Matrix m k) {v w : Matrix m 1} → v ≋ w → Cong M v w
cong-≋ M {v} {w} e = O , λ i j → CommutativeRing.trans R (e i j)
  (CommutativeRing.sym R (CommutativeRing.trans R (CommutativeRing.+-cong R (CommutativeRing.refl R) (·-zeroʳ M i j)) (CommutativeRing.+-identityʳ R _)))

-- A module map Q(M₁) → Q(M₂): Φ·M₁ = M₂·Ψ, so Φ sends relations to relations.
cong-map : ∀ {m₁ k₁ m₂ k₂} (M₁ : Matrix m₁ k₁) (M₂ : Matrix m₂ k₂) (Φ : Matrix m₂ m₁) (Ψ : Matrix k₂ k₁) →
  Φ · M₁ ≋ M₂ · Ψ → ∀ {v w} → Cong M₁ v w → Cong M₂ (Φ · v) (Φ · w)
cong-map M₁ M₂ Φ Ψ e c = cong-right {M = M₂} Ψ (cong-resp {M = Φ · M₁} {M′ = M₂ · Ψ} e (λ _ _ → CommutativeRing.refl R) (λ _ _ → CommutativeRing.refl R) (cong-left Φ c))

-- The K-matrix of the map induced by Φ: row s is the coordinate vector of the image of the s-th basis column.
Fmat : ∀ {m₁ k₁ m₂ k₂} (M₁ : Matrix m₁ k₁) (M₂ : Matrix m₂ k₂) (Φ : Matrix m₂ m₁) → Fin (length M₁) → Fin (length M₂) → Scalar
Fmat M₁ M₂ Φ s t = coordF M₂ (Φ · basis M₁ s) t

-- coordF (Φ·v) = coordF v · Fmat, for any Φ that sends congruent columns to congruent columns.
map-expand′ : ∀ {m₁ k₁ m₂ k₂} (M₁ : Matrix m₁ k₁) (M₂ : Matrix m₂ k₂) (Φ : Matrix m₂ m₁) →
  (∀ {v w} → Cong M₁ v w → Cong M₂ (Φ · v) (Φ · w)) →
  ∀ v t → coordF M₂ (Φ · v) t ≈ᴷ sumᴷ (length M₁) (λ s → CommutativeRing._*_ K (coordF M₁ v s) (Fmat M₁ M₂ Φ s t))
map-expand′ M₁ M₂ Φ pres v t =
  transᴷ (coordF-⇒ M₂ (pres (expand-basis M₁ v)) t)
  (transᴷ (coordF-⇒ M₂ (cong-≋ M₂ (mul-colsum Φ g)) t)
  (transᴷ (coordF-Σ M₂ (λ s → Φ · g s) t)
    (sumᴷ-cong _ λ s → transᴷ (coordF-⇒ M₂ (cong-≋ M₂ (mul-⊙ Φ (basis M₁ s) (coordF M₁ v s))) t)
      (coordF-⊙ M₂ (Φ · basis M₁ s) (coordF M₁ v s) t))))
  where
  g : Fin (length M₁) → Matrix _ 1
  g s = basis M₁ s ⊙ coordF M₁ v s

map-expand : ∀ {m₁ k₁ m₂ k₂} (M₁ : Matrix m₁ k₁) (M₂ : Matrix m₂ k₂) (Φ : Matrix m₂ m₁) (Ψ : Matrix k₂ k₁) →
  Φ · M₁ ≋ M₂ · Ψ → ∀ v t → coordF M₂ (Φ · v) t ≈ᴷ sumᴷ (length M₁) (λ s → CommutativeRing._*_ K (coordF M₁ v s) (Fmat M₁ M₂ Φ s t))
map-expand M₁ M₂ Φ Ψ e = map-expand′ M₁ M₂ Φ (cong-map M₁ M₂ Φ Ψ e)
