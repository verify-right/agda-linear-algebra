{-# OPTIONS --safe --without-K #-}
-- Rank defects of Kronecker products.
--
--   defect-⊗ˡ  Defect r A A′ → Defect (r * q) (A ⊗ B) (A′ ⊗ B)         (B : p × q)
--   defect-⊗ʳ  Defect s B B′ → Defect (n * s) (A ⊗ B) (A ⊗ B′)         (A : m × n)
--   defect-⊗   Defect r A A′ → Defect s B B′ → Defect (r * q + n * s) (A ⊗ B) (A′ ⊗ B′)
--
-- Proof.  A ⊗ B − A′ ⊗ B = (A − A′) ⊗ B = (X·Y) ⊗ (B·I) = (X ⊗ B)·(Y ⊗ I),
-- a factorisation through r·q columns by the mixed-product law
-- (`Matrix.Kronecker.mixed-product`); symmetrically for the second argument.
-- Then A⊗B − A′⊗B′ = (A⊗B − A′⊗B) + (A′⊗B − A′⊗B′) by `defect-trans`.
-- The count r*q + n*s is the width of the two factorisations; it is the
-- natural-number form of the relative bound (r/n + s/q) · (n q).
--
-- Source: statement of `RankErr` Kronecker bound in
--   openai_math/lean/OAI/NumberTheory/Transcendence/MatrixApprox/Tensor.lean
--   (constructive certificate version; proof via mixed product).
open import Algebra.Bundles using (CommutativeRing)

module Matrix.RankDefect.Kronecker {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; _-_; -_; semiring; commutativeSemiring; refl; sym; trans; reflexive;
  +-cong; -‿cong; distribʳ; distribˡ)
open import Matrix.Base semiring using (Matrix; _≋_; ≋-refl; ≋-sym; ≋-trans; _·_; ·-cong; I; ·-identityʳ)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; entry; by-pairs; mixed-product; ⊗-cong)
open import Matrix.RankDefect.Core R
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (combine)
open import Data.Product.Base using (_,_)
import Algebra.Properties.Ring (CommutativeRing.ring R) as RP
import Relation.Binary.PropositionalEquality as ≡

private
  sub-mul : ∀ x y p → (x - y) * p ≈ x * p - y * p
  sub-mul x y p = trans (distribʳ p x (- y)) (+-cong refl (sym (RP.-‿distribˡ-* y p)))

  mul-sub : ∀ p x y → p * (x - y) ≈ p * x - p * y
  mul-sub p x y = trans (distribˡ p x (- y)) (+-cong refl (sym (RP.-‿distribʳ-* p y)))

-- Bilinearity of ⊗ over entrywise difference.
⊗-⊟ˡ : ∀ {m n p q} (A A′ : Matrix m n) (B : Matrix p q) → ((A ⊟ A′) ⊗ B) ≋ ((A ⊗ B) ⊟ (A′ ⊗ B))
⊗-⊟ˡ {m} {n} {p} {q} A A′ B = by-pairs {m} {n} {p} {q} λ i j k l →
  trans (reflexive (entry (A ⊟ A′) B i j k l))
    (trans (sub-mul (A i j) (A′ i j) (B k l))
      (+-cong (sym (reflexive (entry A B i j k l))) (-‿cong (sym (reflexive (entry A′ B i j k l))))))

⊗-⊟ʳ : ∀ {m n p q} (A : Matrix m n) (B B′ : Matrix p q) → (A ⊗ (B ⊟ B′)) ≋ ((A ⊗ B) ⊟ (A ⊗ B′))
⊗-⊟ʳ {m} {n} {p} {q} A B B′ = by-pairs {m} {n} {p} {q} λ i j k l →
  trans (reflexive (entry A (B ⊟ B′) i j k l))
    (trans (mul-sub (A i j) (B k l) (B′ k l))
      (+-cong (sym (reflexive (entry A B i j k l))) (-‿cong (sym (reflexive (entry A B′ i j k l))))))

defect-⊗ˡ : ∀ {m n p q r} {A A′ : Matrix m n} (B : Matrix p q) → Defect r A A′ → Defect (r ℕ.* q) (A ⊗ B) (A′ ⊗ B)
defect-⊗ˡ {m = m} {n} {p} {q} {r} {A} {A′} B (X , Y , e) =
  (X ⊗ B) , (Y ⊗ I {q}) ,
  ≋-trans (≋-sym (⊗-⊟ˡ A A′ B))
    (≋-trans (⊗-cong {m} {n} {p} {q} e (≋-sym (·-identityʳ B)))
      (≋-sym (mixed-product X B Y (I {q}))))

defect-⊗ʳ : ∀ {m n p q s} (A : Matrix m n) {B B′ : Matrix p q} → Defect s B B′ → Defect (n ℕ.* s) (A ⊗ B) (A ⊗ B′)
defect-⊗ʳ {m} {n} {p} {q} {s} A {B} {B′} (X , Y , e) =
  (A ⊗ X) , (I {n} ⊗ Y) ,
  ≋-trans (≋-sym (⊗-⊟ʳ A B B′))
    (≋-trans (⊗-cong {m} {n} {p} {q} (≋-sym (·-identityʳ A)) e)
      (≋-sym (mixed-product A X (I {n}) Y)))

defect-⊗ : ∀ {m n p q r s} {A A′ : Matrix m n} {B B′ : Matrix p q}
         → Defect r A A′ → Defect s B B′ → Defect (r ℕ.* q ℕ.+ n ℕ.* s) (A ⊗ B) (A′ ⊗ B′)
defect-⊗ {A′ = A′} {B = B} dA dB = defect-trans (defect-⊗ˡ B dA) (defect-⊗ʳ A′ dB)
