{-# OPTIONS --safe --without-K #-}

-- The Kronecker product is associative, has the 1 × 1 matrix I as unit and is
-- commutative, up to renaming of indices.
--
-- The sizes (m * n) * p and m * (n * p) are equal but not identical, so the
-- laws compare entries through `resize`, which reads a matrix along equalities
-- of its sizes. The renaming of `swap` is the perfect shuffle, which exchanges
-- the two parts of an index.
--   assoc      A ⊗ (B ⊗ C) = (A ⊗ B) ⊗ C
--   unitˡ      I ⊗ A = A
--   unitʳ      A ⊗ I = A
--   swap       A ⊗ B = B ⊗ A
--   exchange   (A ⊗ I) · (I ⊗ B) = (I ⊗ B) · (A ⊗ I)
--   power-+    the Kronecker power of j + k is the product of the powers of j and k
--   tensor     the Kronecker product is a tensor product on the category of matrices
--   strength   A ↦ I ⊗ A is natural and respects I and products of sizes
-- Reference: R. Horn, C. Johnson, Topics in Matrix Analysis, Cambridge
-- University Press, 1991, section 4.2 (associativity) and Corollary 4.3.10 (exchange).
-- Mathlib: `Matrix.kronecker_assoc`, `Matrix.one_kronecker`
-- (Mathlib/LinearAlgebra/Matrix/Kronecker.lean).
open import Algebra.Bundles using (CommutativeSemiring)

module Matrix.KroneckerMonoidal {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Fin.Base using (Fin; zero; cast; combine; remQuot; toℕ)
open import Data.Fin.Properties using (toℕ-injective; toℕ-cast; toℕ-combine; remQuot-combine; cast-is-id; cast-trans)
open import Data.Nat.Base as ℕ using (ℕ; suc; _^_)
import Data.Nat.Properties as ℕ
open import Data.Product.Base using (proj₁; proj₂)
open import Fin.Elimination using (*-elim)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Matrix.Category R using (category)
open import Matrix.Kronecker R
import Shape.Category as Category
import Shape.Tambara as Tambara
import Shape.Tensor as Tensor

-- A matrix read along equalities of its sizes.
resize : ∀ {m m′ n n′} → .(m ≡ m′) → .(n ≡ n′) → Matrix m′ n′ → Matrix m n
resize p q A i j = A (cast p i) (cast q j)

resize-cong : ∀ {m m′ n n′} .(p : m ≡ m′) .(q : n ≡ n′) {A B : Matrix m′ n′} → A ≋ B → resize p q A ≋ resize p q B
resize-cong p q e i j = e _ _

------------------------------------------------------------------------
-- Indices

cast-assoc : ∀ {m n p} (i : Fin m) (j : Fin n) (k : Fin p) →
  cast (P.sym (ℕ.*-assoc m n p)) (combine i (combine j k)) ≡ combine (combine i j) k
cast-assoc {m} {n} {p} i j k = toℕ-injective (begin
  toℕ (cast _ (combine i (combine j k)))         ≡⟨ toℕ-cast _ (combine i (combine j k)) ⟩
  toℕ (combine i (combine j k))                  ≡⟨ toℕ-combine i (combine j k) ⟩
  n ℕ.* p ℕ.* toℕ i ℕ.+ toℕ (combine j k)        ≡⟨ P.cong (n ℕ.* p ℕ.* toℕ i ℕ.+_) (toℕ-combine j k) ⟩
  n ℕ.* p ℕ.* toℕ i ℕ.+ (p ℕ.* toℕ j ℕ.+ toℕ k)  ≡⟨ ℕ.+-assoc (n ℕ.* p ℕ.* toℕ i) _ _ ⟨
  n ℕ.* p ℕ.* toℕ i ℕ.+ p ℕ.* toℕ j ℕ.+ toℕ k    ≡⟨ P.cong (λ x → x ℕ.* toℕ i ℕ.+ p ℕ.* toℕ j ℕ.+ toℕ k) (ℕ.*-comm n p) ⟩
  p ℕ.* n ℕ.* toℕ i ℕ.+ p ℕ.* toℕ j ℕ.+ toℕ k    ≡⟨ P.cong (λ x → x ℕ.+ p ℕ.* toℕ j ℕ.+ toℕ k) (ℕ.*-assoc p n (toℕ i)) ⟩
  p ℕ.* (n ℕ.* toℕ i) ℕ.+ p ℕ.* toℕ j ℕ.+ toℕ k  ≡⟨ P.cong (ℕ._+ toℕ k) (ℕ.*-distribˡ-+ p (n ℕ.* toℕ i) (toℕ j)) ⟨
  p ℕ.* (n ℕ.* toℕ i ℕ.+ toℕ j) ℕ.+ toℕ k        ≡⟨ P.cong (λ x → p ℕ.* x ℕ.+ toℕ k) (toℕ-combine i j) ⟨
  p ℕ.* toℕ (combine i j) ℕ.+ toℕ k              ≡⟨ toℕ-combine (combine i j) k ⟨
  toℕ (combine (combine i j) k)                  ∎)
  where open P.≡-Reasoning

cast-unitˡ : ∀ {m} (i : Fin m) → cast (P.sym (ℕ.*-identityˡ m)) i ≡ combine {1} zero i
cast-unitˡ {m} i = toℕ-injective (P.trans (toℕ-cast _ i) (P.sym (P.trans (toℕ-combine {1} zero i)
  (P.cong (ℕ._+ toℕ i) (ℕ.*-zeroʳ m)))))

cast-unitʳ : ∀ {m} (i : Fin m) → cast (P.sym (ℕ.*-identityʳ m)) i ≡ combine {m} {1} i zero
cast-unitʳ i = toℕ-injective (P.trans (toℕ-cast _ i) (P.sym (P.trans (toℕ-combine i zero)
  (P.trans (ℕ.+-identityʳ _) (ℕ.*-identityˡ _)))))

-- The perfect shuffle: combine i k ↦ combine k i.
shuffle : ∀ m n → Fin (m ℕ.* n) → Fin (n ℕ.* m)
shuffle m n x = combine (proj₂ (remQuot {m} n x)) (proj₁ (remQuot {m} n x))

shuffle-combine : ∀ m n (i : Fin m) (k : Fin n) → shuffle m n (combine i k) ≡ combine k i
shuffle-combine m n i k = P.cong (λ r → combine (proj₂ r) (proj₁ r)) (remQuot-combine {m} {n} i k)

shuffle-inv : ∀ m n (x : Fin (m ℕ.* n)) → shuffle n m (shuffle m n x) ≡ x
shuffle-inv m n = *-elim m n _ λ i k → P.trans (P.cong (shuffle n m) (shuffle-combine m n i k)) (shuffle-combine n m k i)

shuffle-injective : ∀ m n {x y : Fin (m ℕ.* n)} → shuffle m n x ≡ shuffle m n y → x ≡ y
shuffle-injective m n {x} {y} e = P.trans (P.sym (shuffle-inv m n x)) (P.trans (P.cong (shuffle n m) e) (shuffle-inv m n y))

------------------------------------------------------------------------
-- Laws of the Kronecker product

assoc : ∀ {m m′ n n′ p p′} (A : Matrix m m′) (B : Matrix n n′) (C : Matrix p p′) →
  resize (P.sym (ℕ.*-assoc m n p)) (P.sym (ℕ.*-assoc m′ n′ p′)) ((A ⊗ B) ⊗ C) ≋ A ⊗ (B ⊗ C)
assoc {m} {m′} {n} {n′} {p} {p′} A B C = by-pairs {m} {m′} {n ℕ.* p} {n′ ℕ.* p′} λ i j x y →
  *-elim n p (λ x → Claim i j x y) (λ k r → *-elim n′ p′ (λ y → Claim i j (combine k r) y) (λ l s → entries i j k l r s) y) x
  where
  Claim : Fin m → Fin m′ → Fin (n ℕ.* p) → Fin (n′ ℕ.* p′) → Set ℓ
  Claim i j x y = resize (P.sym (ℕ.*-assoc m n p)) (P.sym (ℕ.*-assoc m′ n′ p′)) ((A ⊗ B) ⊗ C) (combine i x) (combine j y)
    ≈ (A ⊗ (B ⊗ C)) (combine i x) (combine j y)
  entries : ∀ i j k l r s → Claim i j (combine k r) (combine l s)
  entries i j k l r s = trans (reflexive (P.trans (P.cong₂ ((A ⊗ B) ⊗ C) (cast-assoc i k r) (cast-assoc j l s))
      (P.trans (entry (A ⊗ B) C (combine i k) (combine j l) r s) (P.cong (_* C r s) (entry A B i j k l)))))
    (trans (*-assoc _ _ _)
      (reflexive (P.sym (P.trans (entry A (B ⊗ C) i j (combine k r) (combine l s)) (P.cong (A i j *_) (entry B C k l r s))))))

unitˡ : ∀ {m n} (A : Matrix m n) → resize (P.sym (ℕ.*-identityˡ m)) (P.sym (ℕ.*-identityˡ n)) (I {1} ⊗ A) ≋ A
unitˡ A i j = trans (reflexive (P.trans (P.cong₂ (I ⊗ A) (cast-unitˡ i) (cast-unitˡ j)) (entry I A zero zero i j))) (*-identityˡ _)

unitʳ : ∀ {m n} (A : Matrix m n) → resize (P.sym (ℕ.*-identityʳ m)) (P.sym (ℕ.*-identityʳ n)) (A ⊗ I {1}) ≋ A
unitʳ A i j = trans (reflexive (P.trans (P.cong₂ (A ⊗ I) (cast-unitʳ i) (cast-unitʳ j)) (entry A I i j zero zero))) (*-identityʳ _)

swap : ∀ {m m′ n n′} (A : Matrix m m′) (B : Matrix n n′) → A ⊗ B ≋ (λ x y → (B ⊗ A) (shuffle m n x) (shuffle m′ n′ y))
swap {m} {m′} {n} {n′} A B = by-pairs {m} {m′} {n} {n′} λ i j k l →
  trans (reflexive (entry A B i j k l)) (trans (*-comm _ _)
    (reflexive (P.sym (P.trans (P.cong₂ (B ⊗ A) (shuffle-combine m n i k) (shuffle-combine m′ n′ j l)) (entry B A k l i j)))))

------------------------------------------------------------------------
-- Powers add

⊗-resize : ∀ {m m′ n n′ p p′} (e : n ≡ p) (e′ : n′ ≡ p′) (A : Matrix m m′) (B : Matrix p p′) →
  A ⊗ resize e e′ B ≋ resize (P.cong (m ℕ.*_) e) (P.cong (m′ ℕ.*_) e′) (A ⊗ B)
⊗-resize P.refl P.refl A B x y = trans
  (⊗-cong {A = A} {A} (λ _ _ → refl) (λ i j → reflexive (P.cong₂ B (cast-is-id P.refl i) (cast-is-id P.refl j))) x y)
  (reflexive (P.sym (P.cong₂ (A ⊗ B) (cast-is-id P.refl x) (cast-is-id P.refl y))))

power-+ : ∀ {m n} (A : Matrix m n) j k →
  power (j ℕ.+ k) A ≋ resize (ℕ.^-distribˡ-+-* m j k) (ℕ.^-distribˡ-+-* n j k) (power j A ⊗ power k A)
power-+ {m} {n} A ℕ.zero k x y = sym (trans
  (⊗-cong {1} {1} {m ^ k} {n ^ k} {power 0 A} {I} {power k A} {power k A} (λ { zero zero → refl }) (λ _ _ → refl) (cast u x) (cast u′ y))
  (unitˡ (power k A) x y))
  where
  u = P.sym (ℕ.*-identityˡ (m ^ k))
  u′ = P.sym (ℕ.*-identityˡ (n ^ k))
power-+ {m} {n} A (suc j) k x y = begin
  (A ⊗ power (j ℕ.+ k) A) x y                       ≈⟨ ⊗-cong {A = A} {A} (λ _ _ → refl) (power-+ A j k) x y ⟩
  (A ⊗ resize d d′ (power j A ⊗ power k A)) x y     ≈⟨ ⊗-resize d d′ A (power j A ⊗ power k A) x y ⟩
  (A ⊗ (power j A ⊗ power k A)) x′ y′               ≈⟨ assoc A (power j A) (power k A) x′ y′ ⟨
  (power (suc j) A ⊗ power k A) (cast a x′) (cast a′ y′)
    ≡⟨ P.cong₂ (power (suc j) A ⊗ power k A) (cast-trans (P.cong (m ℕ.*_) d) a x) (cast-trans (P.cong (n ℕ.*_) d′) a′ y) ⟩
  resize (ℕ.^-distribˡ-+-* m (suc j) k) (ℕ.^-distribˡ-+-* n (suc j) k) (power (suc j) A ⊗ power k A) x y  ∎
  where
  open import Relation.Binary.Reasoning.Setoid setoid
  d = ℕ.^-distribˡ-+-* m j k
  d′ = ℕ.^-distribˡ-+-* n j k
  a = P.sym (ℕ.*-assoc m (m ^ j) (m ^ k))
  a′ = P.sym (ℕ.*-assoc n (n ^ j) (n ^ k))
  x′ = cast (P.cong (m ℕ.*_) d) x
  y′ = cast (P.cong (n ℕ.*_) d′) y

------------------------------------------------------------------------
-- The category of matrices has a tensor product

tensor : Tensor.IsTensor {Hom = Matrix} {_⊗₀_ = ℕ._*_} {unit = 1} _≋_ I _·_ _⊗_
  (λ {a} {b} → resize (P.sym (ℕ.*-identityˡ a)) (P.sym (ℕ.*-identityˡ b)))
  (λ {a} {b} {c} {d} {e} {f} → resize (P.sym (ℕ.*-assoc a b c)) (P.sym (ℕ.*-assoc d e f)))
tensor = record
  { ⊗-cong  = λ {_} {_} {_} {_} {f} {f′} {g} {g′} → ⊗-cong {A = f} {f′} {g} {g′}
  ; ⊗-id    = λ {a} {b} → identity {a} {b}
  ; ⊗-⨾     = mixed-product
  ; ρ-cong  = λ e i j → e _ _
  ; α-cong  = λ e i j → e _ _
  ; ⊗-unit  = unitˡ
  ; ⊗-assoc = assoc
  }

strength : Tambara.IsTambara {Hom = Matrix} {P = Matrix} {_▷_ = ℕ._*_} {unit = 1} _≋_ I (λ A B M → A · (M · B)) _⊗_
  (λ {a} {b} → resize (P.sym (ℕ.*-identityˡ a)) (P.sym (ℕ.*-identityˡ b)))
  (λ {a} {b} {c} {d} {e} {f} → resize (P.sym (ℕ.*-assoc a b c)) (P.sym (ℕ.*-assoc d e f)))
  (λ m A → I {m} ⊗ A)
strength = Tensor.tensor-strength category tensor

-- A ⊗ B = (A ⊗ I) · (I ⊗ B).
split : ∀ {m m′ n n′} (A : Matrix m m′) (B : Matrix n n′) → A ⊗ B ≋ (A ⊗ I {n}) · (I {m′} ⊗ B)
split = Tensor.split category tensor

-- A ⊗ I and I ⊗ B commute.
exchange : ∀ {m m′ n n′} (A : Matrix m m′) (B : Matrix n n′) → (A ⊗ I {n}) · (I {m′} ⊗ B) ≋ (I {m} ⊗ B) · (A ⊗ I {n′})
exchange = Tensor.exchange category tensor
