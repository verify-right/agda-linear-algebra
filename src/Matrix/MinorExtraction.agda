{-# OPTIONS --safe --without-K #-}
-- Extracting an original minor from a nonzero or non-divisible minor of a product.
--
-- Let L be d × r and A be r × n over a commutative ring, and let q be any element.  By Cauchy–Binet
--   minor (L · A) I K = Σ_J minor L I J · minor A J K        (`Matrix.Compound.minor-product`).
-- If q divides every minor A J K, it divides the left side (`product-minor-dvd`).  Conversely, if
-- q does not divide minor (L · A) I K, and divisibility by q is decidable, then q does not divide
-- minor A J K for some d-word J (`extract-minor`).  No primality of q is used.
-- q = 0 gives the nonvanishing case: a nonzero minor of L · A forces a nonzero minor of A.  For
-- q = πᵇ⁺¹ in a valuation ring it gives the bound "v(minor A J K) ≤ b for some J" whenever
-- v(minor (L · A) I K) ≤ b, without a valuation of zero.
-- The word J ranges over all d-words, so the minor found need not use increasing indices.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea, 1959, Ch. I, §2 (Binet–Cauchy).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.MinorExtraction {c ℓ} (R : CommutativeRing c ℓ) where


open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (any?)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Product.Base using (Σ-syntax; ∃; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Level using (Level)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (¬?; decidable-stable)
open import Relation.Unary using (Pred; Decidable)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_)
open import Matrix.Determinant R using (box-scale; box-cong)
open import Matrix.CauchyBinet R using (increasing-weight)
open import Matrix.Compound R using (Word; minor; Σinc; Σinc-cong; minor-product)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

private variable m r n d : ℕ
private variable ℓ′ : Level

infix 4 _∣_
_∣_ : Carrier → Carrier → Set (c ⊔ ℓ)
q ∣ x = Σ[ y ∈ Carrier ] x ≈ q * y

Σinc-scale : ∀ {k} q (F : Word k d → Carrier) → Σinc (λ K → q * F K) ≈ q * Σinc F
Σinc-scale {d} {k} q F = trans
  (box-cong {m = k} {d = d} (λ K → solve 3 (λ w x f → w :* (x :* f) := x :* (w :* f)) refl (increasing-weight K) q (F K)))
  (box-scale {m = k} {d = d} q (λ K → increasing-weight K * F K))

-- If q divides every minor of A on the columns J, it divides every minor of L · A on J.
product-minor-dvd : ∀ q (L : Matrix m r) (A : Matrix r n) (I : Word m d) (J : Word n d) →
  (∀ K → q ∣ minor A K J) → q ∣ minor (L · A) I J
product-minor-dvd {r = r} q L A I J h = Σinc (λ K → minor L I K * proj₁ (h K)) ,
  trans (minor-product L A I J)
    (trans (Σinc-cong (λ K → trans (*-congˡ (proj₂ (h K)))
        (solve 3 (λ l q′ y → l :* (q′ :* y) := q′ :* (l :* y)) refl (minor L I K) q (proj₁ (h K)))))
      (Σinc-scale q (λ K → minor L I K * proj₁ (h K))))

-- Decide existence over d-words.
any-word? : ∀ {k} (P : Pred (Vec (Fin k) d) ℓ′) → Decidable P → Dec (∃ P)
any-word? {d = zero} P P? with P? []
... | yes p = yes ([] , p)
... | no ¬p = no (λ { ([] , p) → ¬p p })
any-word? {d = suc d} P P? with any? (λ a → any-word? (λ w → P (a ∷ w)) (λ w → P? (a ∷ w)))
... | yes (a , w , p) = yes (a ∷ w , p)
... | no ¬e = no (λ { (a ∷ w , p) → ¬e (a , w , p) })

-- A minor of A that q does not divide.
extract-minor : ∀ q → (∀ x → Dec (q ∣ x)) → (L : Matrix m r) (A : Matrix r n) (I : Word m d) (J : Word n d) →
  ¬ q ∣ minor (L · A) I J → Σ[ K ∈ Word r d ] ¬ q ∣ minor A K J
extract-minor q q? L A I J nd with any-word? (λ K → ¬ q ∣ minor A K J) (λ K → ¬? (q? (minor A K J)))
... | yes e = e
... | no none = ⊥-elim (nd (product-minor-dvd q L A I J (λ K → decidable-stable (q? (minor A K J)) (λ nk → none (K , nk)))))
