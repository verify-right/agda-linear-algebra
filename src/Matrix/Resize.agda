{-# OPTIONS --safe --without-K #-}
-- Renaming the indices of a matrix along an equality of sizes.
--
-- `resize p q A` reads A along m ≡ m′ and n ≡ n′. `rename p` is the identity
-- matrix read along p. It is a functor from sizes and their equalities to
-- matrices (`rename-refl`, `rename-trans`), and resize is multiplication by it
-- (`resize-rename`).
--
-- The equality argument is irrelevant, because ℕ is a set. So two products of
-- renamings with the same ends are equal. For a tensor product ⊠ that respects
-- identity matrices and whose sizes are associative and have a unit, this
-- gives the coherence laws (`Coherence.triangle`, `Coherence.pentagon`).
-- Reference: S. Mac Lane, Categories for the Working Mathematician, 2nd ed.,
-- 1998, chapter VII, section 1.
open import Algebra.Bundles using (Semiring)
module Matrix.Resize {c ℓ} (R : Semiring c ℓ) where

open Semiring R hiding (zero)
open import Data.Fin.Base using (cast)
open import Data.Fin.Properties using (cast-is-id)
open import Data.Nat.Base using (ℕ)
open import Matrix.Base R
open import Relation.Binary.PropositionalEquality as P using (_≡_)

resize : ∀ {m m′ n n′} → .(m ≡ m′) → .(n ≡ n′) → Matrix m′ n′ → Matrix m n
resize p q A i j = A (cast p i) (cast q j)

resize-cong : ∀ {m m′ n n′} .(p : m ≡ m′) .(q : n ≡ n′) {A B : Matrix m′ n′} → A ≋ B → resize p q A ≋ resize p q B
resize-cong p q e i j = e _ _

rename : ∀ {m n} → .(m ≡ n) → Matrix m n
rename p i j = I (cast p i) j

rename-refl : ∀ {n} → rename {n} P.refl ≋ I
rename-refl i j = reflexive (P.cong (λ i → I i j) (cast-is-id P.refl i))

rename-trans : ∀ {m n k} (p : m ≡ n) (q : n ≡ k) → rename p · rename q ≋ rename (P.trans p q)
rename-trans P.refl q = ≋-trans (·-cong rename-refl (≋-refl {A = rename q})) (·-identityˡ (rename q))

resize-rename : ∀ {m m′ n n′} (p : m ≡ m′) (q : n ≡ n′) (A : Matrix m′ n′) → resize p q A ≋ rename p · A · rename (P.sym q)
resize-rename P.refl P.refl A = ≋-trans
  (λ i j → reflexive (P.cong₂ A (cast-is-id P.refl i) (cast-is-id P.refl j)))
  (≋-sym (≋-trans (·-cong (≋-trans (·-cong rename-refl (≋-refl {A = A})) (·-identityˡ A)) rename-refl) (·-identityʳ A)))

module Coherence {_∙_ : ℕ → ℕ → ℕ} {unit : ℕ}
  (∙-assoc : ∀ a b c → (a ∙ b) ∙ c ≡ a ∙ (b ∙ c)) (∙-identityˡ : ∀ a → unit ∙ a ≡ a) (∙-identityʳ : ∀ a → a ∙ unit ≡ a)
  (_⊠_ : ∀ {m n p q} → Matrix m n → Matrix p q → Matrix (m ∙ p) (n ∙ q))
  (⊠-cong : ∀ {m n p q} {A A′ : Matrix m n} {B B′ : Matrix p q} → A ≋ A′ → B ≋ B′ → (A ⊠ B) ≋ (A′ ⊠ B′))
  (⊠-I : ∀ {m p} → (I {m} ⊠ I {p}) ≋ I) where

  rename-⊠ : ∀ {m n p q} (e : m ≡ n) (f : p ≡ q) → (rename e ⊠ rename f) ≋ rename (P.cong₂ _∙_ e f)
  rename-⊠ {m} {p = p} P.refl P.refl = ≋-trans (⊠-cong {A = rename P.refl} {I {m}} {rename P.refl} {I {p}} rename-refl rename-refl)
    (≋-trans (⊠-I {m} {p}) (≋-sym rename-refl))

  -- The associator (a ∙ b) ∙ c → a ∙ (b ∙ c) and the unitors.
  α : ∀ a b c → Matrix ((a ∙ b) ∙ c) (a ∙ (b ∙ c))
  α a b c = rename (∙-assoc a b c)

  λ′ : ∀ a → Matrix (unit ∙ a) a
  λ′ a = rename (∙-identityˡ a)

  ρ′ : ∀ a → Matrix (a ∙ unit) a
  ρ′ a = rename (∙-identityʳ a)

  private
    onˡ : ∀ {m n} (e : m ≡ n) p → (rename e ⊠ I {p}) ≋ rename (P.cong (_∙ p) e)
    onˡ P.refl p = ≋-trans (⊠-cong {B = I {p}} {I {p}} rename-refl ≋-refl) (≋-trans ⊠-I (≋-sym rename-refl))

    onʳ : ∀ m {p q} (e : p ≡ q) → (I {m} ⊠ rename e) ≋ rename (P.cong (m ∙_) e)
    onʳ m P.refl = ≋-trans (⊠-cong {A = I {m}} {I {m}} ≋-refl rename-refl) (≋-trans ⊠-I (≋-sym rename-refl))

  triangle : ∀ a b → α a unit b · (I {a} ⊠ λ′ b) ≋ (ρ′ a ⊠ I {b})
  triangle a b = ≋-trans (·-cong (≋-refl {A = α a unit b}) (onʳ a (∙-identityˡ b)))
    (≋-trans (rename-trans (∙-assoc a unit b) (P.cong (a ∙_) (∙-identityˡ b))) (≋-sym (onˡ (∙-identityʳ a) b)))

  pentagon : ∀ a b c d → (α a b c ⊠ I {d}) · α a (b ∙ c) d · (I {a} ⊠ α b c d) ≋ α (a ∙ b) c d · α a b (c ∙ d)
  pentagon a b c d = ≋-trans
    (·-cong (≋-trans (·-cong (onˡ (∙-assoc a b c) d) (≋-refl {A = α a (b ∙ c) d})) (rename-trans (P.cong (_∙ d) (∙-assoc a b c)) (∙-assoc a (b ∙ c) d)))
      (onʳ a (∙-assoc b c d)))
    (≋-trans (rename-trans (P.trans (P.cong (_∙ d) (∙-assoc a b c)) (∙-assoc a (b ∙ c) d)) (P.cong (a ∙_) (∙-assoc b c d)))
      (≋-sym (rename-trans (∙-assoc (a ∙ b) c d) (∙-assoc a b (c ∙ d)))))
