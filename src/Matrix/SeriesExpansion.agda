{-# OPTIONS --safe --without-K #-}
-- Expanding a matrix over K[X]/(Xᴺ) into a matrix over K.
--
-- Replace each entry p of an m × n matrix over the truncated ring by its N × N multiplication matrix
-- `Polynomial.SeriesMatrix.tm p` (multiplication by p in the basis 1, X, …, Xᴺ⁻¹). This gives an (m·N) × (n·N)
-- matrix `expand` over K, indexed by `combine i a` (block i, offset a). It is multiplicative:
--     expand (A · B) ≋ expand A · expand B       (`expand-mul`),
-- by the product law `Polynomial.SeriesMatrix.product`, the nested-sum law `Polynomial.FinSum.sum-nested` and
-- additivity of tm; `expand-I` shows that the identity expands to the identity.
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
import Matrix.IdentityBlocks (CommutativeRing.semiring K) as IK
open import Polynomial.SeriesMatrix K using (tm-one-diag; tm-one-off)
open import Data.Fin.Properties using (_≟_; toℕ-injective)
open import Polynomial.ListRing K using (const)

open CommutativeRing K using (Carrier; _≈_; _+_; _*_; 0#; refl; sym; trans; zeroˡ)
  renaming (+-cong to +ᴷ-cong)
open import Relation.Nullary using (yes; no; Dec; ¬_; contradiction)
open CommutativeRing K using (1#)
import Data.Nat.Properties as NP
open import Data.List.Base using ([])
import Data.Fin.Base as Fin

module _ (N : ℕ) where
  private RN = truncated N
  import Matrix.Base (CommutativeRing.semiring (truncated N)) as MR
  import Matrix.IdentityBlocks (CommutativeRing.semiring (truncated N)) as IR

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

  I-block-same : ∀ {m} (i : Fin m) (a b : Fin N) → MK.I {m ℕ.* N} (combine i a) (combine i b) ≈ MK.I a b
  I-block-same Fin.zero a b = IK.I-ll _ a b
  I-block-same (Fin.suc i) a b = trans (IK.I-rr N (combine i a) (combine i b)) (I-block-same i a b)

  I-block-diff : ∀ {m} (i j : Fin m) (a b : Fin N) → ¬ (i PE.≡ j) → MK.I {m ℕ.* N} (combine i a) (combine j b) ≈ 0#
  I-block-diff Fin.zero Fin.zero a b ne = contradiction PE.refl ne
  I-block-diff Fin.zero (Fin.suc j) a b ne = IK.I-lr _ a (combine j b)
  I-block-diff (Fin.suc i) Fin.zero a b ne = IK.I-rl _ b (combine i a)
  I-block-diff (Fin.suc i) (Fin.suc j) a b ne = trans (IK.I-rr N (combine i a) (combine j b)) (I-block-diff i j a b (λ e → ne (PE.cong Fin.suc e)))

  expand-I-combine : ∀ {m} (i j : Fin m) (a b : Fin N) → expand (MR.I {m}) (combine i a) (combine j b) ≈ MK.I (combine i a) (combine j b)
  expand-I-combine i j a b = trans (expand-combine MR.I i a j b) (go (i ≟ j))
    where
    go : Dec (i PE.≡ j) → tm (MR.I i j) (toℕ a) (toℕ b) ≈ MK.I (combine i a) (combine j b)
    go (no ne) = trans (tm-cong _ [] (toℕ a) (toℕ b) (toℕ<n a) (IR.I-off i j ne)) (trans (tm-zero (toℕ a) (toℕ b)) (sym (I-block-diff i j a b ne)))
    go (yes PE.refl) = trans (tm-cong _ (const 1#) (toℕ a) (toℕ b) (toℕ<n a) (IR.I-same i)) (trans (diag (a ≟ b)) (sym (I-block-same i a b)))
      where
      diag : Dec (a PE.≡ b) → tm (const 1#) (toℕ a) (toℕ b) ≈ MK.I a b
      diag (yes PE.refl) = trans (tm-one-diag (toℕ a)) (sym (IK.I-same a))
      diag (no na) = trans (tm-one-off (toℕ a) (toℕ b) (λ e → na (toℕ-injective e))) (sym (IK.I-off a b na))

  expand-I : ∀ {m} → expand (MR.I {m}) MK.≋ MK.I
  expand-I {m} p q =
    PE.subst₂ (λ x y → expand (MR.I {m}) x y ≈ MK.I x y) (combine-remQuot {m} N p) (combine-remQuot {m} N q)
      (expand-I-combine (proj₁ (remQuot {m} N p)) (proj₁ (remQuot {m} N q)) (proj₂ (remQuot {m} N p)) (proj₂ (remQuot {m} N q)))
