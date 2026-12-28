{-# OPTIONS --safe --without-K #-}
-- Laws of gcds of finite families and of minor gcds.
--
--   `family-gcd-scale`     gcd_r (c·f_r) = c·gcd_r f_r;
--   `family-gcd-product`   g ∣ c·(f_r·h_s) for all r, s gives g ∣ c·(gcd f · gcd h);
--   `family-gcd-support`   entries that vanish outside S do not change the gcd over S;
--   `columns-minor`        det M divides the determinant of any selection of the columns of M, repeats allowed;
--   `minors-gcd-transpose` a matrix and its transpose have the same minor gcds;
--   `nonzero-minors`       a nonzero gcd of t×t minors forces t ≤ rank.
module Arithmetic.MinorGcdLaws where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _≤_)
import Data.Nat.Properties as NP
open import Data.Nat.GCD using (gcd; c*gcd[m,n]≡gcd[cm,cn])
import Data.Nat.Divisibility as ND
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (any?)
open import Data.Integer.Base using (ℤ; +_) renaming (∣_∣ to abs)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (∣ᵤ⇒∣; ∣⇒∣ᵤ)
open import Data.Product.Base using (∃; _,_)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Nullary.Decidable using (¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; cong₂; sym; trans; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; I; _·_; ·-identityʳ)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong; det-mul)
open import Matrix.Determinant.Transpose Z.+-*-commutativeRing using (det-transpose)
open import Data.Rational.Base using (0ℚ)
import Data.Rational.Properties as Q
open import Arithmetic.IntegerRational using (ι; injective; isRingHomomorphism)
open import Matrix.Determinant Q.+-*-commutativeRing using () renaming (det to detℚ)
open import Matrix.Determinant.Hom Z.+-*-commutativeRing Q.+-*-commutativeRing ι isRingHomomorphism using (det-hom)
open import Arithmetic.TorsionDeterminantalDivisor using (family-gcd; family-gcd-divides; family-gcd-greatest;
  minor; choice; minors-gcd; minors-gcd-divides; minors-gcd-greatest)
open import Arithmetic.RationalRank using (Rank)

private
  variable m n t : ℕ

family-gcd-scale : ∀ {k} c (f : Fin k → ℕ) → family-gcd (λ i → c * f i) ≡ c * family-gcd f
family-gcd-scale {zero} c f = sym (NP.*-zeroʳ c)
family-gcd-scale {suc k} c f = trans (cong (gcd (c * f zero)) (family-gcd-scale c (λ i → f (suc i))))
  (sym (c*gcd[m,n]≡gcd[cm,cn] c (f zero) _))

private
  scaled : ∀ {k} g c (f : Fin k → ℕ) → (∀ i → g ND.∣ c * f i) → g ND.∣ c * family-gcd f
  scaled g c f e = subst (g ND.∣_) (family-gcd-scale c f) (family-gcd-greatest (λ i → c * f i) e)

family-gcd-product : ∀ {p q g c} (f : Fin p → ℕ) (h : Fin q → ℕ) → (∀ r s → g ND.∣ c * (f r * h s)) →
  g ND.∣ c * (family-gcd f * family-gcd h)
family-gcd-product {g = g} {c} f h e = subst (g ND.∣_) (swap (family-gcd h) (family-gcd f))
  (scaled g (c * family-gcd h) f λ r → subst (g ND.∣_) (sym (swap′ (family-gcd h) (f r)))
    (scaled g (c * f r) h λ s → subst (g ND.∣_) (sym (NP.*-assoc c (f r) (h s))) (e r s)))
  where
  swap′ : ∀ x y → (c * x) * y ≡ (c * y) * x
  swap′ x y = trans (NP.*-assoc c x y) (trans (cong (c *_) (NP.*-comm x y)) (sym (NP.*-assoc c y x)))
  swap : ∀ x y → (c * x) * y ≡ c * (y * x)
  swap x y = trans (NP.*-assoc c x y) (cong (c *_) (NP.*-comm x y))

family-gcd-cong : ∀ {k} {f g : Fin k → ℕ} → (∀ i → f i ≡ g i) → family-gcd f ≡ family-gcd g
family-gcd-cong {zero} e = refl
family-gcd-cong {suc k} e = cong₂ gcd (e zero) (family-gcd-cong (λ i → e (suc i)))

family-gcd-support : ∀ {k l} (f : Fin k → ℕ) (e : Fin l → Fin k) → (∀ i → f i ≢ 0 → ∃ λ a → e a ≡ i) →
  family-gcd f ≡ family-gcd (λ a → f (e a))
family-gcd-support f e hit = ND.∣-antisym
  (family-gcd-greatest (λ a → f (e a)) (λ a → family-gcd-divides f (e a)))
  (family-gcd-greatest f each)
  where
  each : ∀ i → family-gcd (λ a → f (e a)) ND.∣ f i
  each i with f i NP.≟ 0
  ... | yes z = subst (family-gcd (λ a → f (e a)) ND.∣_) (sym z) (family-gcd (λ a → f (e a)) ND.∣0)
  ... | no nz with hit i nz
  ...   | a , q = subst (λ x → family-gcd (λ a → f (e a)) ND.∣ f x) q (family-gcd-divides (λ a → f (e a)) a)

columns-minor : (M : Matrix t t) (l : Fin t → Fin t) → abs (det M) ND.∣ abs (det (λ a b → M a (l b)))
columns-minor M l = subst (abs (det M) ND.∣_) (sym (trans (cong abs eq) (Z.abs-* (det M) (det E))))
  (ND.m∣m*n (abs (det E)))
  where
  E : Matrix _ _
  E c b = I c (l b)
  eq : det (λ a b → M a (l b)) ≡ det M Data.Integer.Base.* det E
  eq = trans (det-cong (λ a b → sym (·-identityʳ M a (l b)))) (det-mul M E)

minors-gcd-transpose : (A : Matrix m n) (k : ℕ) → minors-gcd (λ j i → A i j) k ≡ minors-gcd A k
minors-gcd-transpose A k = ND.∣-antisym (half (λ j i → A i j)) (half A)
  where
  half : ∀ {m n} (A : Matrix m n) → minors-gcd A k ND.∣ minors-gcd (λ j i → A i j) k
  half A = minors-gcd-greatest (λ j i → A i j) k λ i l →
    subst (minors-gcd A k ND.∣_) (cong abs (sym (det-transpose (λ a b → A (l a) (i b)))))
      (minors-gcd-divides A k l i)

nonzero-minors : (A : Matrix m n) {r : ℕ} → Rank (λ i j → ι (A i j)) r → minors-gcd A t ≢ 0 → t ≤ r
nonzero-minors {m} {n} {t} A rk nz
  with any? {n = m Data.Nat.Base.^ t} (λ i → any? {n = n Data.Nat.Base.^ t}
         (λ l → ¬? (det (minor A (choice m t i) (choice n t l)) Z.≟ + 0)))
... | yes (i , l , d) = Rank.maximal rk (choice m t i) (choice n t l)
  (λ z → d (injective {y = + 0} (trans (det-hom (λ a b → A (choice m t i a) (choice n t l b))) z)))
... | no none = ⊥-elim (nz (ND.0∣⇒≡0 (family-gcd-greatest {m Data.Nat.Base.^ t} _ λ i →
  family-gcd-greatest {n Data.Nat.Base.^ t} _ λ l → subst (0 ND.∣_) (sym (cong abs (vanish i l))) (0 ND.∣0))))
  where
  vanish : ∀ i l → det (minor A (choice m t i) (choice n t l)) ≡ + 0
  vanish i l with det (minor A (choice m t i) (choice n t l)) Z.≟ + 0
  ... | yes z = z
  ... | no d = ⊥-elim (none (i , l , d))
