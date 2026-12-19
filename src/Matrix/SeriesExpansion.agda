{-# OPTIONS --safe --without-K #-}
-- Expanding a matrix over K[X]/(Xᴺ) into a matrix over K.
--
-- Replace each entry p of an m × n matrix over the truncated ring by its N × N multiplication matrix
-- `Polynomial.SeriesMatrix.tm p` (multiplication by p in the basis 1, X, …, Xᴺ⁻¹). This gives an (m·N) × (n·N)
-- matrix `expand` over K, indexed by `combine i a` (block i, offset a). It is multiplicative:
--     expand (A · B) ≋ expand A · expand B       (`expand-mul`),
-- by the product law `Polynomial.SeriesMatrix.product`, the nested-sum law `Polynomial.FinSum.sum-nested` and
-- additivity of tm. Expansion of the identity is not proved here.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.SeriesExpansion {c ℓ} (K : CommutativeRing c ℓ) where

open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; toℕ; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine; combine-remQuot; toℕ<n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as PE
open import Polynomial.ListRing K using (Poly; coeff; _+ₚ_)
open import Polynomial.ListTruncated K using (_≈[_]_; low; truncated)
open import Polynomial.SeriesMatrix K using (tm; tm-in; tm-out; tm-+; product)
open import Polynomial.FinSum K using (sum≈sumN; sum-nested)
import Matrix.Base (CommutativeRing.semiring K) as MK

open CommutativeRing K using (Carrier; _≈_; _+_; _*_; 0#; refl; sym; trans; zeroˡ)
  renaming (+-cong to +ᴷ-cong)
open import Relation.Nullary using (yes; no; Dec)
import Data.Nat.Properties as NP
open import Data.List.Base using ([])
import Data.Fin.Base as Fin

module _ (N : ℕ) where
  private RN = truncated N
  import Matrix.Base (CommutativeRing.semiring (truncated N)) as MR

  expandᵖ : ∀ {m n} → MR.Matrix m n → Fin m × Fin N → Fin n × Fin N → Carrier
  expandᵖ A (i , a) (j , b) = tm (A i j) (toℕ a) (toℕ b)

  expand : ∀ {m n} → MR.Matrix m n → MK.Matrix (m ℕ.* N) (n ℕ.* N)
  expand {m} {n} A p q = expandᵖ A (remQuot {m} N p) (remQuot {n} N q)

  expand-combine : ∀ {m n} (A : MR.Matrix m n) i a j b → expand A (combine i a) (combine j b) ≈ tm (A i j) (toℕ a) (toℕ b)
  expand-combine {m} {n} A i a j b =
    PE.subst₂ (λ x y → expandᵖ A x y ≈ tm (A i j) (toℕ a) (toℕ b)) (PE.sym (remQuot-combine {k = N} i a)) (PE.sym (remQuot-combine {k = N} j b)) refl

  -- tm respects equality modulo Xᴺ on rows below N, and sends 0 to 0.
  tm-cong : ∀ p q a b → a ℕ.< N → p ≈[ N ] q → tm p a b ≈ tm q a b
  tm-cong p q a b lt e = go (b NP.≤? a)
    where
    go : Dec (b ℕ.≤ a) → tm p a b ≈ tm q a b
    go (yes ba) = trans (tm-in p a b ba) (trans (low e (a ℕ.∸ b) (NP.≤-<-trans (NP.m∸n≤m a b) lt)) (sym (tm-in q a b ba)))
    go (no nba) = trans (tm-out p a b nba) (sym (tm-out q a b nba))

  tm-zero : ∀ a b → tm [] a b ≈ 0#
  tm-zero a b = go (b NP.≤? a)
    where
    go : Dec (b ℕ.≤ a) → tm [] a b ≈ 0#
    go (yes ba) = tm-in [] a b ba
    go (no nba) = tm-out [] a b nba

  tm-sum : ∀ n (f : Fin n → Poly) a b → tm (MR.sum f) a b ≈ MK.sum (λ k → tm (f k) a b)
  tm-sum ℕ.zero f a b = tm-zero a b
  tm-sum (ℕ.suc n) f a b = trans (tm-+ (f Fin.zero) (MR.sum (λ k → f (Fin.suc k))) a b) (+ᴷ-cong refl (tm-sum n (λ k → f (Fin.suc k)) a b))
    where import Data.Fin.Base as Fin

  expand-mul-combine : ∀ {m k n} (A : MR.Matrix m k) (B : MR.Matrix k n) i a j b →
    expand (A MR.· B) (combine i a) (combine j b) ≈ (expand A MK.· expand B) (combine i a) (combine j b)
  expand-mul-combine {m} {k} {n} A B i a j b =
    trans (expand-combine (A MR.· B) i a j b)
    (trans (tm-sum k (λ l → A i l *ᴿ B l j) (toℕ a) (toℕ b))
    (sym (trans (sum-nested k N (λ r → expand A (combine i a) r * expand B r (combine j b)))
         (MK.sum-cong-≋ (λ l → trans (MK.sum-cong-≋ (λ c → *-cong′ l c))
                                (trans (sum≈sumN N (λ c → tm (A i l) (toℕ a) c * tm (B l j) c (toℕ b)))
                                       (product N (A i l) (B l j) (toℕ a) (toℕ b) (toℕ<n a))))))))
    where
    open import Polynomial.ListRing K using (_*ₚ_)
    _*ᴿ_ = _*ₚ_
    *-cong′ : ∀ l c → expand A (combine i a) (combine l c) * expand B (combine l c) (combine j b) ≈ tm (A i l) (toℕ a) (toℕ c) * tm (B l j) (toℕ c) (toℕ b)
    *-cong′ l c = CommutativeRing.*-cong K (expand-combine A i a l c) (expand-combine B l c j b)

  expand-mul : ∀ {m k n} (A : MR.Matrix m k) (B : MR.Matrix k n) → expand (A MR.· B) MK.≋ (expand A MK.· expand B)
  expand-mul {m} {k} {n} A B p q =
    PE.subst₂ (λ x y → expand (A MR.· B) x y ≈ (expand A MK.· expand B) x y)
      (combine-remQuot {m} N p) (combine-remQuot {n} N q)
      (expand-mul-combine A B (proj₁ (remQuot {m} N p)) (proj₂ (remQuot {m} N p)) (proj₁ (remQuot {n} N q)) (proj₂ (remQuot {n} N q)))
