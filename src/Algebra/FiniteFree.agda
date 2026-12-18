{-# OPTIONS --safe --without-K #-}
-- The regular representation of a finite free commutative algebra.
--
-- A commutative R-algebra with basis e₀, …, e_{n−1} is given by structure
-- constants  e_i e_j = Σ_k c i j k · e_k  (`Table`) that are commutative,
-- associative and have a unit vector u = Σ u_i e_i. Elements are coordinate
-- vectors a : Fin n → R. Multiplication by a has the matrix
--   (M a) k j = Σ_i a_i · c i j k          (`M`),
-- and the product is a ⊙ b = M a · b      (`_⊙_`).
-- Results (R any commutative ring):
--   * `M-+`, `M-scale`: a ↦ M a is R-linear;
--   * `M-mul`: M (a ⊙ b) = M a · M b, and `M-one`: M u = I;
--   * `trace`, `norm`: Tr a = tr (M a), N a = det (M a); `trace-+`,
--     `norm-mul` (N(a ⊙ b) = N a · N b), `norm-one`;
--   * `unit-criterion`: if N a is invertible in R then a ⊙ b = u for an
--     explicit b = (N a)⁻¹ · adj (M a) u (adjugate formula).
-- No division: associativity of the table is the only hypothesis used for
-- `M-mul`. Instances: `Algebra.QuadraticAlgebra` (θ² = Aθ + B).
-- References: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter VI, §5 (norm and trace of a finite free algebra, regular
--   representation); N. Bourbaki, Algèbre, Chap. III, §9. Constructive
--   counterpart of Mathlib `Algebra.norm`, `Algebra.trace`
--   (Mathlib/RingTheory/Norm/Defs.lean, Mathlib/RingTheory/Trace/Defs.lean).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.FiniteFree {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
import Level
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary using (yes; no)
open import Data.Product.Base using (Σ; _,_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; I; _≋_; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; delta-left; delta-right; ·-assoc)
open import Matrix.Determinant R using (det; det-mul; det-cong; det-identity)
open import Matrix.CauchyBinet R using (I-diag; I-off)
open import Matrix.Adjugate R using (adj; adjugate-diagonal; adjugate-off)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)

El : ℕ → Set c
El n = Fin n → Carrier

-- Structure constants of a commutative associative unital algebra.
record Table (n : ℕ) : Set (c Level.⊔ ℓ) where
  field
    c-const : Fin n → Fin n → Fin n → Carrier
    one : El n
    assoc : ∀ p q j k → sum (λ i → c-const p q i * c-const i j k) ≈ sum (λ l → c-const q j l * c-const p l k)
    one-unit : ∀ k j → sum (λ i → one i * c-const i j k) ≈ I k j
    comm : ∀ i j k → c-const i j k ≈ c-const j i k

module _ {n : ℕ} (T : Table n) where
  open Table T
  open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)

  -- Multiplication by a, and the product.
  M : El n → Matrix n n
  M a k j = sum (λ i → a i * c-const i j k)

  infixl 7 _⊙_
  _⊙_ : El n → El n → El n
  (a ⊙ b) k = sum (λ j → M a k j * b j)

  trace′ : El n → Carrier
  trace′ a = sum {n} (λ k → M a k k)

  M-+ : (a b : El n) → ∀ k j → M (λ i → a i + b i) k j ≈ M a k j + M b k j
  M-+ a b k j = trans (sum-cong-≋ {n} (λ i → distribʳ _ _ _)) (∑-distrib-+ (λ i → a i * c-const i j k) (λ i → b i * c-const i j k))

  M-scale : (x : Carrier) (a : El n) → ∀ k j → M (λ i → x * a i) k j ≈ x * M a k j
  M-scale x a k j = trans (sum-cong-≋ {n} (λ i → *-assoc _ _ _)) (sym (*-distribˡ-sum {n} x (λ i → a i * c-const i j k)))

  M-cong : {a b : El n} → (∀ i → a i ≈ b i) → M a ≋ M b
  M-cong e k j = sum-cong-≋ {n} (λ i → *-congʳ (e i))

  trace-cong : {a b : El n} → (∀ i → a i ≈ b i) → trace′ a ≈ trace′ b
  trace-cong e = sum-cong-≋ {n} (λ k → M-cong e k k)

  M-one : M one ≋ I
  M-one k j = one-unit k j

  M-mul : (a b : El n) → M (a ⊙ b) ≋ M a · M b
  M-mul a b k j = trans lhs (sym rhs)
    where
    G : Carrier
    G = sum {n} (λ p → sum {n} (λ m → a p * b m * sum {n} (λ t → c-const m j t * c-const p t k)))

    lhs : M (a ⊙ b) k j ≈ G
    lhs = begin
      sum {n} (λ i → (sum {n} (λ l → sum {n} (λ p → a p * c-const p l i) * b l)) * c-const i j k)
        ≈⟨ sum-cong-≋ {n} (λ i → trans (*-distribʳ-sum {n} (c-const i j k) _) (sum-cong-≋ {n} (λ l → trans (*-congʳ (*-distribʳ-sum {n} (b l) _)) (*-distribʳ-sum {n} (c-const i j k) _)))) ⟩
      sum {n} (λ i → sum {n} (λ l → sum {n} (λ p → a p * c-const p l i * b l * c-const i j k)))
        ≈⟨ ∑-comm {n} {n} (λ i l → sum {n} (λ p → a p * c-const p l i * b l * c-const i j k)) ⟩
      sum {n} (λ l → sum {n} (λ i → sum {n} (λ p → a p * c-const p l i * b l * c-const i j k)))
        ≈⟨ sum-cong-≋ {n} (λ l → ∑-comm {n} {n} (λ i p → a p * c-const p l i * b l * c-const i j k)) ⟩
      sum {n} (λ l → sum {n} (λ p → sum {n} (λ i → a p * c-const p l i * b l * c-const i j k)))
        ≈⟨ ∑-comm {n} {n} (λ l p → sum {n} (λ i → a p * c-const p l i * b l * c-const i j k)) ⟩
      sum {n} (λ p → sum {n} (λ l → sum {n} (λ i → a p * c-const p l i * b l * c-const i j k)))
        ≈⟨ sum-cong-≋ {n} (λ p → sum-cong-≋ {n} (λ l → trans
             (sum-cong-≋ {n} (λ i → solve 4 (λ x y z w → x :* y :* z :* w := (x :* z) :* (y :* w)) refl (a p) (c-const p l i) (b l) (c-const i j k)))
             (trans (sym (*-distribˡ-sum {n} (a p * b l) (λ i → c-const p l i * c-const i j k)))
               (*-congˡ (assoc p l j k))))) ⟩
      sum {n} (λ p → sum {n} (λ l → a p * b l * sum {n} (λ t → c-const l j t * c-const p t k)))
        ≈⟨ reflexive P.refl ⟩
      G ∎

    rhs : (M a · M b) k j ≈ G
    rhs = begin
      sum {n} (λ t → sum {n} (λ p → a p * c-const p t k) * sum {n} (λ m → b m * c-const m j t))
        ≈⟨ sum-cong-≋ {n} (λ t → trans (*-distribʳ-sum {n} _ _) (sum-cong-≋ {n} (λ p → trans (*-congˡ (reflexive P.refl)) (*-distribˡ-sum {n} _ _)))) ⟩
      sum {n} (λ t → sum {n} (λ p → sum {n} (λ m → a p * c-const p t k * (b m * c-const m j t))))
        ≈⟨ ∑-comm {n} {n} (λ t p → sum {n} (λ m → a p * c-const p t k * (b m * c-const m j t))) ⟩
      sum {n} (λ p → sum {n} (λ t → sum {n} (λ m → a p * c-const p t k * (b m * c-const m j t))))
        ≈⟨ sum-cong-≋ {n} (λ p → ∑-comm {n} {n} (λ t m → a p * c-const p t k * (b m * c-const m j t))) ⟩
      sum {n} (λ p → sum {n} (λ m → sum {n} (λ t → a p * c-const p t k * (b m * c-const m j t))))
        ≈⟨ sum-cong-≋ {n} (λ p → sum-cong-≋ {n} (λ m → trans
             (sum-cong-≋ {n} (λ t → solve 4 (λ x y z w → x :* y :* (z :* w) := (x :* z) :* (w :* y)) refl (a p) (c-const p t k) (b m) (c-const m j t)))
             (sym (*-distribˡ-sum {n} (a p * b m) (λ t → c-const m j t * c-const p t k))))) ⟩
      G ∎

  trace : El n → Carrier
  trace = trace′

  trace-+ : (a b : El n) → trace (λ i → a i + b i) ≈ trace a + trace b
  trace-+ a b = trans (sum-cong-≋ {n} (λ k → M-+ a b k k)) (∑-distrib-+ (λ k → M a k k) (λ k → M b k k))

  norm : El n → Carrier
  norm a = det (M a)

  norm-mul : (a b : El n) → norm (a ⊙ b) ≈ norm a * norm b
  norm-mul a b = trans (det-cong (M-mul a b)) (det-mul (M a) (M b))

  norm-one : norm one ≈ 1#
  norm-one = trans (det-cong M-one) (det-identity n)

  private
    adj-scalar : (A : Matrix n n) (k l : Fin n) → (A · adj A) k l ≈ det A * I k l
    adj-scalar A k l with k ≟ l
    ... | yes P.refl = trans (adjugate-diagonal A k) (trans (sym (*-identityʳ _)) (*-congˡ (sym (I-diag k))))
    ... | no ne = trans (adjugate-off A k l ne) (sym (trans (*-congˡ (I-off ne)) (zeroʳ _)))

  -- If N a is invertible, a has the inverse b = (N a)⁻¹ · adj (M a) · u.
  unit-criterion : (a : El n) (x : Carrier) → norm a * x ≈ 1# →
    Σ (El n) (λ b → ∀ k → (a ⊙ b) k ≈ one k)
  unit-criterion a x nx = b , λ k → begin
    sum {n} (λ j → M a k j * (x * sum {n} (λ l → adj (M a) j l * one l)))
      ≈⟨ sum-cong-≋ {n} (λ j → trans (sym (*-assoc _ _ _)) (trans (*-congʳ (*-comm _ _)) (*-assoc _ _ _))) ⟩
    sum {n} (λ j → x * (M a k j * sum {n} (λ l → adj (M a) j l * one l)))
      ≈⟨ sym (*-distribˡ-sum {n} x _) ⟩
    x * sum {n} (λ j → M a k j * sum {n} (λ l → adj (M a) j l * one l))
      ≈⟨ *-congˡ (sum-cong-≋ {n} (λ j → *-distribˡ-sum {n} (M a k j) _)) ⟩
    x * sum {n} (λ j → sum {n} (λ l → M a k j * (adj (M a) j l * one l)))
      ≈⟨ *-congˡ (∑-comm {n} {n} (λ j l → M a k j * (adj (M a) j l * one l))) ⟩
    x * sum {n} (λ l → sum {n} (λ j → M a k j * (adj (M a) j l * one l)))
      ≈⟨ *-congˡ (sum-cong-≋ {n} (λ l → trans (sum-cong-≋ {n} (λ j → sym (*-assoc _ _ _))) (sym (*-distribʳ-sum {n} (one l) (λ j → M a k j * adj (M a) j l))))) ⟩
    x * sum {n} (λ l → (M a · adj (M a)) k l * one l)
      ≈⟨ *-congˡ (sum-cong-≋ {n} (λ l → *-congʳ (adj-scalar (M a) k l))) ⟩
    x * sum {n} (λ l → det (M a) * I k l * one l)
      ≈⟨ *-congˡ (trans (sum-cong-≋ {n} (λ l → *-assoc _ _ _)) (trans (sym (*-distribˡ-sum {n} (det (M a)) (λ l → I k l * one l))) (*-congˡ (delta-left k one)))) ⟩
    x * (det (M a) * one k)
      ≈⟨ trans (sym (*-assoc _ _ _)) (trans (*-congʳ (*-comm _ _)) (trans (*-congʳ nx) (*-identityˡ _))) ⟩
    one k ∎
    where b : El n
          b k = x * sum {n} (λ l → adj (M a) k l * one l)
