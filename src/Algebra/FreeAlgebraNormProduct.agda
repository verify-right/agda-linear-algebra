{-# OPTIONS --safe --without-K #-}
-- The ring of a finite free commutative algebra, and the structure constants of a product.
--
--   * `algebraRing T`: coordinate vectors with the product `_⊙_` of a `Table` form a commutative ring;
--     `scalar-isRingHomomorphism`: r ↦ r·1 is a ring homomorphism into it.
--   * `Product.table`: a commutative, associative, unital product on Rⁿ that is linear in its first argument,
--     x ∙ y = Σ_i x_i (e_i ∙ y), comes from the table c_ijk = (e_i ∙ e_j)_k, and `_⊙_` of that table is ∙.
-- Reference: N. Bourbaki, Algèbre, Chap. III, §1.7 (multiplication table of a basis).
open import Algebra.Bundles using (CommutativeRing)
module Algebra.FreeAlgebraNormProduct {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; _·_; I; _≋_; sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum; delta-left; delta-right; ·-assoc)
open import Matrix.Identity semiring using (I-sym)
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (∑-distrib-+)
open import Algebra.FiniteFree R
open import Algebra.FreeAlgebraTrace R using (scalar)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
open import Algebra.Properties.Ring ring using (-‿distribˡ-*)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)

module _ {n : ℕ} (T : Table n) where
  open Table T

  _∙_ : El n → El n → El n
  _∙_ = _⊙_ T

  ⊙-cong : ∀ {a a′ b b′ : El n} → (∀ i → a i ≈ a′ i) → (∀ i → b i ≈ b′ i) → ∀ k → (a ∙ b) k ≈ (a′ ∙ b′) k
  ⊙-cong e f k = sum-cong-≋ {n} (λ j → *-cong (M-cong T e k j) (f j))

  ⊙-comm : ∀ a b k → (a ∙ b) k ≈ (b ∙ a) k
  ⊙-comm a b k = begin
    sum {n} (λ j → sum {n} (λ i → a i * c-const i j k) * b j)
      ≈⟨ sum-cong-≋ {n} (λ j → *-distribʳ-sum {n} (b j) (λ i → a i * c-const i j k)) ⟩
    sum {n} (λ j → sum {n} (λ i → a i * c-const i j k * b j))
      ≈⟨ ∑-comm {n} {n} (λ j i → a i * c-const i j k * b j) ⟩
    sum {n} (λ i → sum {n} (λ j → a i * c-const i j k * b j))
      ≈⟨ sum-cong-≋ {n} (λ i → trans (sum-cong-≋ {n} (λ j → trans (solve 3 (λ x y z → x :* y :* z := z :* y :* x) refl (a i) (c-const i j k) (b j))
           (*-congʳ (*-congˡ (comm i j k))))) (sym (*-distribʳ-sum {n} (a i) (λ j → b j * c-const j i k)))) ⟩
    sum {n} (λ i → sum {n} (λ j → b j * c-const j i k) * a i) ∎

  ⊙-identityˡ : ∀ a k → (one ∙ a) k ≈ a k
  ⊙-identityˡ a k = trans (sum-cong-≋ {n} (λ j → *-congʳ (M-one T k j))) (delta-left k a)

  ⊙-identityʳ : ∀ a k → (a ∙ one) k ≈ a k
  ⊙-identityʳ a k = trans (⊙-comm a one k) (⊙-identityˡ a k)

  ⊙-assoc : ∀ a b d k → ((a ∙ b) ∙ d) k ≈ (a ∙ (b ∙ d)) k
  ⊙-assoc a b d k = begin
    sum {n} (λ j → M T (a ∙ b) k j * d j)
      ≈⟨ sum-cong-≋ {n} (λ j → *-congʳ (M-mul T a b k j)) ⟩
    sum {n} (λ j → sum {n} (λ l → M T a k l * M T b l j) * d j)
      ≈⟨ sum-cong-≋ {n} (λ j → *-distribʳ-sum {n} (d j) (λ l → M T a k l * M T b l j)) ⟩
    sum {n} (λ j → sum {n} (λ l → M T a k l * M T b l j * d j))
      ≈⟨ ∑-comm {n} {n} (λ j l → M T a k l * M T b l j * d j) ⟩
    sum {n} (λ l → sum {n} (λ j → M T a k l * M T b l j * d j))
      ≈⟨ sum-cong-≋ {n} (λ l → trans (sum-cong-≋ {n} (λ j → *-assoc _ _ _)) (sym (*-distribˡ-sum {n} (M T a k l) (λ j → M T b l j * d j)))) ⟩
    sum {n} (λ l → M T a k l * (b ∙ d) l) ∎

  ⊙-distribˡ : ∀ a b d k → (a ∙ (λ i → b i + d i)) k ≈ (a ∙ b) k + (a ∙ d) k
  ⊙-distribˡ a b d k = trans (sum-cong-≋ {n} (λ j → distribˡ _ _ _)) (∑-distrib-+ (λ j → M T a k j * b j) (λ j → M T a k j * d j))

  ⊙-distribʳ : ∀ d a b k → ((λ i → a i + b i) ∙ d) k ≈ (a ∙ d) k + (b ∙ d) k
  ⊙-distribʳ d a b k = trans (⊙-comm (λ i → a i + b i) d k) (trans (⊙-distribˡ d a b k) (+-cong (⊙-comm d a k) (⊙-comm d b k)))

  -- M a has the columns a ∙ e_j.
  M-column : ∀ a k j → M T a k j ≈ (a ∙ (λ i → I i j)) k
  M-column a k j = sym (trans (sum-cong-≋ {n} (λ i → *-comm _ _)) (trans (sum-cong-≋ {n} (λ i → *-congʳ (reflexive (I-sym i j)))) (delta-left j (M T a k))))

  algebraRing : CommutativeRing c ℓ
  algebraRing = record
    { Carrier = El n
    ; _≈_ = λ a b → ∀ i → a i ≈ b i
    ; _+_ = λ a b i → a i + b i
    ; _*_ = _∙_
    ; -_ = λ a i → - a i
    ; 0# = λ _ → 0#
    ; 1# = one
    ; isCommutativeRing = record
      { isRing = record
        { +-isAbelianGroup = record
          { isGroup = record
            { isMonoid = record
              { isSemigroup = record
                { isMagma = record
                  { isEquivalence = record { refl = λ i → refl ; sym = λ e i → sym (e i) ; trans = λ e f i → trans (e i) (f i) }
                  ; ∙-cong = λ e f i → +-cong (e i) (f i) }
                ; assoc = λ a b d i → +-assoc _ _ _ }
              ; identity = (λ a i → +-identityˡ _) , (λ a i → +-identityʳ _) }
            ; inverse = (λ a i → -‿inverseˡ _) , (λ a i → -‿inverseʳ _)
            ; ⁻¹-cong = λ e i → -‿cong (e i) }
          ; comm = λ a b i → +-comm _ _ }
        ; *-cong = ⊙-cong
        ; *-assoc = ⊙-assoc
        ; *-identity = ⊙-identityˡ , ⊙-identityʳ
        ; distrib = ⊙-distribˡ , ⊙-distribʳ }
      ; *-comm = ⊙-comm } }

  -- r ↦ r·1 is a ring homomorphism into the algebra.
  scalar-isRingHomomorphism : IsRingHomomorphism rawRing (CommutativeRing.rawRing algebraRing) (scalar T)
  scalar-isRingHomomorphism = record
    { isSemiringHomomorphism = record
      { isNearSemiringHomomorphism = record
        { +-isMonoidHomomorphism = record
          { isMagmaHomomorphism = record
            { isRelHomomorphism = record { cong = λ e i → *-congʳ e }
            ; homo = λ x y i → distribʳ (one i) x y }
          ; ε-homo = λ i → zeroˡ (one i) }
        ; *-homo = scalar-* }
      ; 1#-homo = λ i → *-identityˡ (one i) }
    ; -‿homo = λ x i → sym (-‿distribˡ-* x (one i)) }
    where
    scalar-* : ∀ x y k → scalar T (x * y) k ≈ (scalar T x ∙ scalar T y) k
    scalar-* x y k = sym (trans
      (sum-cong-≋ {n} (λ j → trans (*-congʳ (trans (M-scale T x one k j) (*-congˡ (M-one T k j))))
        (solve 3 (λ x d z → x :* d :* z := d :* (x :* z)) refl x (I k j) (scalar T y j))))
      (trans (delta-left k (λ j → x * scalar T y j)) (sym (*-assoc x y (one k)))))

module Product {n : ℕ} (_⋆_ : El n → El n → El n) (u : El n)
  (cong : ∀ {a a′ b b′ : El n} → (∀ i → a i ≈ a′ i) → (∀ i → b i ≈ b′ i) → ∀ k → (a ⋆ b) k ≈ (a′ ⋆ b′) k)
  (linear : ∀ x y k → (x ⋆ y) k ≈ sum {n} (λ i → x i * ((λ j → I j i) ⋆ y) k))
  (comm : ∀ a b k → (a ⋆ b) k ≈ (b ⋆ a) k)
  (assoc : ∀ a b d k → ((a ⋆ b) ⋆ d) k ≈ (a ⋆ (b ⋆ d)) k)
  (identity : ∀ a k → (u ⋆ a) k ≈ a k)
  where

  private
    e : Fin n → El n
    e i j = I j i

  table : Table n
  table = record
    { c-const = λ i j k → (e i ⋆ e j) k
    ; one = u
    ; assoc = λ p q j k → trans (sym (linear (e p ⋆ e q) (e j) k)) (trans (assoc (e p) (e q) (e j) k)
        (trans (comm (e p) (e q ⋆ e j) k) (trans (linear (e q ⋆ e j) (e p) k) (sum-cong-≋ {n} (λ l → *-congˡ (comm (e l) (e p) k))))))
    ; one-unit = λ k j → trans (sym (linear u (e j) k)) (identity (e j) k)
    ; comm = λ i j k → comm (e i) (e j) k
    }

  -- The product of the table is the given product.
  table-⊙ : ∀ a b k → _⊙_ table a b k ≈ (a ⋆ b) k
  table-⊙ a b k = begin
    sum {n} (λ j → sum {n} (λ i → a i * (e i ⋆ e j) k) * b j)
      ≈⟨ sum-cong-≋ {n} (λ j → trans (*-congʳ (sym (linear a (e j) k))) (trans (*-comm _ _) (*-congˡ (comm a (e j) k)))) ⟩
    sum {n} (λ j → b j * (e j ⋆ a) k)
      ≈⟨ sym (linear b a k) ⟩
    (b ⋆ a) k
      ≈⟨ comm b a k ⟩
    (a ⋆ b) k ∎

  -- Its multiplication matrix.
  table-M : ∀ a k j → M table a k j ≈ (a ⋆ e j) k
  table-M a k j = sym (linear a (e j) k)
