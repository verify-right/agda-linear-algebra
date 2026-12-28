{-# OPTIONS --safe --without-K #-}
-- A decidable maximal absolute minor over ℚ (exhaustive search).
--
-- For A : m × n over ℚ and a size k, a k × k minor is A[p, q] for index vectors
-- p : Vec (Fin m) k and q : Vec (Fin n) k; repeated indices give a repeated row or
-- column, hence determinant 0, so the search ranges over all p and q without loss.
--   * `maximal-rows`:  A : (1+m) × k has a row selection p maximizing |det A[p, ·]|.
--   * `maximal-minor`: A : (1+m) × (1+n) has p, q maximizing |det A[p, q]|.
--   * `zero-or-nonzero`: either every k × k minor vanishes or the maximal one is nonzero.
-- Finite maximization over the (1+m)ᵏ resp. (1+m)ᵏ(1+n)ᵏ candidates is by induction on
-- k, using only totality of ≤ on ℚ. The search is exponential in k; verifying a
-- claimed maximizer is the same search, and checking a nonzero minor is one determinant.
-- The same argument gives an argmax over any finite family with a total preorder.
-- Statements checked on small instances by `examples/python/bc34_maximal_minor.py` in agda-tensor-geometry.
module Matrix.MaximalMinor where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.Rational.Base using (ℚ; 0ℚ; _≤_; ∣_∣)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; subst)
open import Relation.Nullary using (yes; no)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) using (Matrix)
open import Matrix.Determinant Q.+-*-commutativeRing using (det)

minor : ∀ {m n k} → Matrix m n → Vec (Fin m) k → Vec (Fin n) k → Matrix k k
minor A p q a b = A (lookup p a) (lookup q b)

rowsOf : ∀ {m k} → Matrix m k → Vec (Fin m) k → Matrix k k
rowsOf A p a b = A (lookup p a) b

------------------------------------------------------------------------
-- Finite argmax by induction.

Max : ∀ {X : Set} → (X → ℚ) → Set
Max {X} f = Σ X λ x → ∀ y → f y ≤ f x

private
  pick : ∀ {m} (f : Fin (suc (suc m)) → ℚ) (i : Fin (suc m)) → (∀ j → f (suc j) ≤ f (suc i)) →
         (f zero ≤ f (suc i) ⊎ f (suc i) ≤ f zero) → Max f
  pick f i h (inj₁ z≤) = suc i , λ { zero → z≤ ; (suc j) → h j }
  pick f i h (inj₂ ≤z) = zero , λ { zero → Q.≤-refl ; (suc j) → Q.≤-trans (h j) ≤z }

argmax-fin : ∀ {m} (f : Fin (suc m) → ℚ) → Max f
argmax-fin {zero} f = zero , λ { zero → Q.≤-refl }
argmax-fin {suc m} f = pick f (proj₁ best) (proj₂ best) (Q.≤-total (f zero) (f (suc (proj₁ best))))
  where best = argmax-fin (λ i → f (suc i))

-- Maximum over all index vectors of length k.
argmax-vec : ∀ {m} k (F : Vec (Fin (suc m)) k → ℚ) → Max F
argmax-vec zero F = [] , λ { [] → Q.≤-refl }
argmax-vec {m} (suc k) F = (proj₁ top ∷ proj₁ (inner (proj₁ top))) , bound
  where
  inner : ∀ a → Max (λ q → F (a ∷ q))
  inner a = argmax-vec k (λ q → F (a ∷ q))
  top : Max (λ a → F (a ∷ proj₁ (inner a)))
  top = argmax-fin (λ a → F (a ∷ proj₁ (inner a)))
  bound : ∀ y → F y ≤ F (proj₁ top ∷ proj₁ (inner (proj₁ top)))
  bound (b ∷ q) = Q.≤-trans (proj₂ (inner b) q) (proj₂ top b)

------------------------------------------------------------------------
-- Maximal minors.

maximal-rows : ∀ {m k} (A : Matrix (suc m) k) →
  Σ (Vec (Fin (suc m)) k) λ p → ∀ p′ → ∣ det (rowsOf A p′) ∣ ≤ ∣ det (rowsOf A p) ∣
maximal-rows A = argmax-vec _ (λ p → ∣ det (rowsOf A p) ∣)

maximal-minor : ∀ {m n} k (A : Matrix (suc m) (suc n)) →
  Σ (Vec (Fin (suc m)) k × Vec (Fin (suc n)) k) λ { (p , q) →
    ∀ p′ q′ → ∣ det (minor A p′ q′) ∣ ≤ ∣ det (minor A p q) ∣ }
maximal-minor {m} {n} k A = (proj₁ top , proj₁ (inner (proj₁ top))) , bound
  where
  inner : ∀ p → Max (λ q → ∣ det (minor A p q) ∣)
  inner p = argmax-vec k (λ q → ∣ det (minor A p q) ∣)
  top : Max (λ p → ∣ det (minor A p (proj₁ (inner p))) ∣)
  top = argmax-vec k (λ p → ∣ det (minor A p (proj₁ (inner p))) ∣)
  bound : ∀ p′ q′ → ∣ det (minor A p′ q′) ∣ ≤ ∣ det (minor A (proj₁ top) (proj₁ (inner (proj₁ top)))) ∣
  bound p′ q′ = Q.≤-trans (proj₂ (inner p′) q′) (proj₂ top p′)

-- If the maximal minor is zero, every k × k minor is zero.
zero-or-nonzero : ∀ {m n} k (A : Matrix (suc m) (suc n)) →
  (∀ p q → det (minor A p q) ≡ 0ℚ) ⊎ Σ (Vec (Fin (suc m)) k × Vec (Fin (suc n)) k) λ { (p , q) → det (minor A p q) ≢ 0ℚ }
zero-or-nonzero k A = decide (maximal-minor k A)
  where
  decide : (Σ (Vec (Fin (suc _)) k × Vec (Fin (suc _)) k) λ { (p , q) →
              ∀ p′ q′ → ∣ det (minor A p′ q′) ∣ ≤ ∣ det (minor A p q) ∣ }) → _
  decide ((p , q) , bd) with det (minor A p q) Q.≟ 0ℚ
  ... | no ne = inj₂ ((p , q) , ne)
  ... | yes eq = inj₁ λ p′ q′ → Q.∣p∣≡0⇒p≡0 _ (Q.≤-antisym
      (subst (∣ det (minor A p′ q′) ∣ ≤_) (cong ∣_∣ eq) (bd p′ q′)) (Q.0≤∣p∣ _))
