{-# OPTIONS --safe --without-K #-}
-- Rank defects under multiplication, scaling and reindexing.
--
--   defect-mulL   Defect r A B → Defect r (M · A) (M · B)
--   defect-mulR   Defect r A B → Defect r (A · N) (B · N)
--   defect-mul    Defect r A A′ → Defect s B B′ → Defect (r ℕ.+ s) (A · B) (A′ · B′)
--   defect-smul   Defect r A B → Defect r (c ⋆ A) (c ⋆ B)
--   defect-reindex  Defect r A B → Defect r (A ∘ (f, g)) (B ∘ (f, g))
--
-- `defect-mul` follows from A·B − A′·B′ = (A − A′)·B + A′·(B − B′), that is,
-- from `defect-mulR`, `defect-mulL` and `defect-trans`.
--
-- Source (statements ported; constructive certificates):
--   `RankErr.mul_left`, `RankErr.mul_right`, `RankErr.mul`, `RankErr.smul`,
--   `RankErr.reindex` in
--   openai_math/lean/OAI/NumberTheory/Transcendence/MatrixApprox/RankErr.lean.
-- The relative budgets are not combined here; see `Matrix.RankDefect.Core.rel-trans`.
open import Algebra.Bundles using (CommutativeRing)

module Matrix.RankDefect.Compose {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; _-_; -_; semiring; ring; refl; sym; trans;
  +-cong; *-cong; *-assoc; distribˡ; distribʳ)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _≋_; ≋-refl; ≋-sym; ≋-trans; _·_; ·-cong; ·-assoc;
  *-distribˡ-sum)
open import Matrix.RankDefect.Core R
import Algebra.Properties.Ring ring as RP
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
import Relation.Binary.PropositionalEquality as ≡

private
  mul-sub : ∀ p x y → p * (x - y) ≈ p * x - p * y
  mul-sub p x y = trans (distribˡ p x (- y)) (+-cong refl (sym (RP.-‿distribʳ-* p y)))

  sub-mul : ∀ x y p → (x - y) * p ≈ x * p - y * p
  sub-mul x y p = trans (distribʳ p x (- y)) (+-cong refl (sym (RP.-‿distribˡ-* y p)))

-- M · (A − B) = M·A − M·B  and  (A − B) · N = A·N − B·N
mul-⊟ˡ : ∀ {m k n} (M : Matrix m k) (A B : Matrix k n) → (M · (A ⊟ B)) ≋ ((M · A) ⊟ (M · B))
mul-⊟ˡ {k = k} M A B i j =
  trans (sum-cong-≋ {k} (λ l → mul-sub (M i l) (A l j) (B l j))) (sum-sub (λ l → M i l * A l j) (λ l → M i l * B l j))

mul-⊟ʳ : ∀ {m k n} (A B : Matrix m k) (N : Matrix k n) → ((A ⊟ B) · N) ≋ ((A · N) ⊟ (B · N))
mul-⊟ʳ {k = k} A B N i j =
  trans (sum-cong-≋ {k} (λ l → sub-mul (A i l) (B i l) (N l j))) (sum-sub (λ l → A i l * N l j) (λ l → B i l * N l j))

defect-mulL : ∀ {m k n r} (M : Matrix m k) {A B : Matrix k n} → Defect r A B → Defect r (M · A) (M · B)
defect-mulL M {A} {B} (X , Y , e) =
  (M · X) , Y , ≋-trans (≋-sym (mul-⊟ˡ M A B)) (≋-trans (·-cong ≋-refl e) (≋-sym (·-assoc M X Y)))

defect-mulR : ∀ {m k n r} {A B : Matrix m k} (N : Matrix k n) → Defect r A B → Defect r (A · N) (B · N)
defect-mulR {A = A} {B} N (X , Y , e) =
  X , (Y · N) , ≋-trans (≋-sym (mul-⊟ʳ A B N)) (≋-trans (·-cong e ≋-refl) (·-assoc X Y N))

defect-mul : ∀ {m k n r s} {A A′ : Matrix m k} {B B′ : Matrix k n}
           → Defect r A A′ → Defect s B B′ → Defect (r ℕ.+ s) (A · B) (A′ · B′)
defect-mul {A′ = A′} {B = B} dA dB = defect-trans (defect-mulR B dA) (defect-mulL A′ dB)

-- Scalar multiple c ⋆ A.
infixr 7 _⋆_
_⋆_ : ∀ {m n} → Carrier → Matrix m n → Matrix m n
(a ⋆ A) i j = a * A i j

defect-smul : ∀ {m n r} (a : Carrier) {A B : Matrix m n} → Defect r A B → Defect r (a ⋆ A) (a ⋆ B)
defect-smul {r = r} a {A} {B} (X , Y , e) =
  (a ⋆ X) , Y , λ i j →
    trans (sym (mul-sub a (A i j) (B i j)))
      (trans (*-cong refl (e i j))
        (trans (*-distribˡ-sum {r} a (λ l → X i l * Y l j))
               (sum-cong-≋ {r} (λ l → sym (*-assoc a (X i l) (Y l j))))))

-- Selecting rows by f and columns by g.
reindex : ∀ {m n m′ n′} → (Fin m′ → Fin m) → (Fin n′ → Fin n) → Matrix m n → Matrix m′ n′
reindex f g A i j = A (f i) (g j)

defect-reindex : ∀ {m n m′ n′ r} (f : Fin m′ → Fin m) (g : Fin n′ → Fin n) {A B : Matrix m n}
               → Defect r A B → Defect r (reindex f g A) (reindex f g B)
defect-reindex f g (X , Y , e) = (λ i l → X (f i) l) , (λ l j → Y l (g j)) , λ i j → e (f i) (g j)
