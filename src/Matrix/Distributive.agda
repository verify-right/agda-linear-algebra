{-# OPTIONS --safe --without-K #-}
-- The two tensor products of matrices, ⊕ (sizes add) and ⊗ (sizes multiply).
--
--   distribʳ   (A ⊕ B) ⊗ C = (A ⊗ C) ⊕ (B ⊗ C), up to renaming of indices
--   Sum, Product   triangle and pentagon for ⊕ and for ⊗
-- Reference: M. Laplaza, Coherence for distributivity, 1972,
-- https://doi.org/10.1007/BFb0059555 (categories with two tensor products).
open import Algebra.Bundles using (CommutativeSemiring)
module Matrix.Distributive {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero; distribʳ)
open import Data.Fin.Base using (Fin; cast; combine; toℕ; _↑ˡ_; _↑ʳ_)
open import Data.Fin.Properties using (toℕ-injective; toℕ-cast; toℕ-combine; toℕ-↑ˡ; toℕ-↑ʳ)
open import Data.Nat.Base as ℕ using (ℕ)
import Data.Nat.Properties as ℕ
open import Fin.Elimination using (+-elim)
open import Matrix.BlockSum semiring using (_⊕_; ⊕-cong; ⊕-I; ⊕-ll; ⊕-lr; ⊕-rl; ⊕-rr)
open import Matrix.Kronecker R
open import Matrix.Resize semiring using (resize; module Coherence)
open import Relation.Binary.PropositionalEquality as P using (_≡_)

module Sum = Coherence {ℕ._+_} {0} ℕ.+-assoc ℕ.+-identityˡ ℕ.+-identityʳ _⊕_ ⊕-cong (λ {m} {p} → ⊕-I {m} {p})
module Product = Coherence {ℕ._*_} {1} ℕ.*-assoc ℕ.*-identityˡ ℕ.*-identityʳ _⊗_
  (λ {_} {_} {_} {_} {A} {A′} {B} {B′} → ⊗-cong {A = A} {A′} {B} {B′}) (λ {m} {p} → identity {m} {p})

module _ (m n p : ℕ) where
  private
    e = ℕ.*-distribʳ-+ p m n

  cast-ˡ : ∀ (i : Fin m) (k : Fin p) → cast e (combine (i ↑ˡ n) k) ≡ combine i k ↑ˡ (n ℕ.* p)
  cast-ˡ i k = toℕ-injective (P.trans (toℕ-cast e _) (P.trans (toℕ-combine (i ↑ˡ n) k)
    (P.trans (P.cong (λ x → p ℕ.* x ℕ.+ toℕ k) (toℕ-↑ˡ i n))
      (P.sym (P.trans (toℕ-↑ˡ (combine i k) _) (toℕ-combine i k))))))

  cast-ʳ : ∀ (j : Fin n) (k : Fin p) → cast e (combine (m ↑ʳ j) k) ≡ (m ℕ.* p) ↑ʳ combine j k
  cast-ʳ j k = toℕ-injective (begin
    toℕ (cast e (combine (m ↑ʳ j) k))      ≡⟨ toℕ-cast e _ ⟩
    toℕ (combine (m ↑ʳ j) k)               ≡⟨ toℕ-combine (m ↑ʳ j) k ⟩
    p ℕ.* toℕ (m ↑ʳ j) ℕ.+ toℕ k           ≡⟨ P.cong (λ x → p ℕ.* x ℕ.+ toℕ k) (toℕ-↑ʳ m j) ⟩
    p ℕ.* (m ℕ.+ toℕ j) ℕ.+ toℕ k          ≡⟨ P.cong (ℕ._+ toℕ k) (ℕ.*-distribˡ-+ p m (toℕ j)) ⟩
    p ℕ.* m ℕ.+ p ℕ.* toℕ j ℕ.+ toℕ k      ≡⟨ ℕ.+-assoc (p ℕ.* m) _ _ ⟩
    p ℕ.* m ℕ.+ (p ℕ.* toℕ j ℕ.+ toℕ k)    ≡⟨ P.cong₂ ℕ._+_ (ℕ.*-comm p m) (P.sym (toℕ-combine j k)) ⟩
    m ℕ.* p ℕ.+ toℕ (combine j k)          ≡⟨ toℕ-↑ʳ (m ℕ.* p) (combine j k) ⟨
    toℕ ((m ℕ.* p) ↑ʳ combine j k)         ∎)
    where open P.≡-Reasoning

distribʳ : ∀ {m m′ n n′ p p′} (A : Matrix m m′) (B : Matrix n n′) (C : Matrix p p′) →
  (A ⊕ B) ⊗ C ≋ resize (ℕ.*-distribʳ-+ p m n) (ℕ.*-distribʳ-+ p′ m′ n′) ((A ⊗ C) ⊕ (B ⊗ C))
distribʳ {m} {m′} {n} {n′} {p} {p′} A B C = by-pairs {m ℕ.+ n} {m′ ℕ.+ n′} {p} {p′} λ i j k l →
  +-elim m (λ i → Claim i j k l)
    (λ i → +-elim m′ (λ j → Claim (i ↑ˡ n) j k l)
      (λ j → at (⊕-ll A B i j) (cast-ˡ m n p i k) (cast-ˡ m′ n′ p′ j l) (trans (reflexive (⊕-ll AC BC _ _)) (reflexive (entry A C i j k l))))
      (λ j → at (⊕-lr A B i j) (cast-ˡ m n p i k) (cast-ʳ m′ n′ p′ j l) (trans (reflexive (⊕-lr AC BC _ _)) (sym (zeroˡ _)))) j)
    (λ i → +-elim m′ (λ j → Claim (m ↑ʳ i) j k l)
      (λ j → at (⊕-rl A B i j) (cast-ʳ m n p i k) (cast-ˡ m′ n′ p′ j l) (trans (reflexive (⊕-rl AC BC _ _)) (sym (zeroˡ _))))
      (λ j → at (⊕-rr A B i j) (cast-ʳ m n p i k) (cast-ʳ m′ n′ p′ j l) (trans (reflexive (⊕-rr AC BC _ _)) (reflexive (entry B C i j k l)))) j)
    i
  where
  AC = A ⊗ C
  BC = B ⊗ C
  e = ℕ.*-distribʳ-+ p m n
  e′ = ℕ.*-distribʳ-+ p′ m′ n′
  Claim : Fin (m ℕ.+ n) → Fin (m′ ℕ.+ n′) → Fin p → Fin p′ → Set ℓ
  Claim i j k l = ((A ⊕ B) ⊗ C) (combine i k) (combine j l) ≈ resize e e′ (AC ⊕ BC) (combine i k) (combine j l)
  at : ∀ {i j k l v x y} → (A ⊕ B) i j ≡ v → cast e (combine i k) ≡ x → cast e′ (combine j l) ≡ y →
    (AC ⊕ BC) x y ≈ v * C k l → Claim i j k l
  at {i} {j} {k} {l} a r s u = trans (reflexive (P.trans (entry (A ⊕ B) C i j k l) (P.cong (_* C k l) a)))
    (sym (trans (reflexive (P.cong₂ (AC ⊕ BC) r s)) u))
