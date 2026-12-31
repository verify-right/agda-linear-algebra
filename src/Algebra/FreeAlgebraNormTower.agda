{-# OPTIONS --safe --without-K #-}
-- Norm and trace in a tower A / B / R of finite free commutative algebras.
--
-- B has a table `TB` of size n over R, and A has a table `TA` of size m over the ring of B. The products of the two
-- bases give a table `tower` of size m·n for A over R, with blocks M_B((M_{A/B} x)_ij). Hence
--     N_{A/R} x = N_{B/R} (N_{A/B} x)      (`norm-tower`, by `Algebra.FreeAlgebraNormBlock.det-blocks`),
--     Tr_{A/R} x = Tr_{B/R} (Tr_{A/B} x)   (`trace-tower`).
-- The coordinates of x over B are `lift x i k = x (combine i k)`.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter VI, §5, Theorem 5.1 (field case);
--   N. Bourbaki, Algèbre, Chap. III, §9.4.
-- Related: Mathlib `Algebra.norm_norm`, `Algebra.trace_trace`.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.FreeAlgebraNormTower {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; combine; remQuot)
open import Data.Fin.Properties using (remQuot-combine)
open import Data.Product.Base using (proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring using (Matrix; I; _≋_; sum; sum-cong-≋; ·-identityʳ)
open import Matrix.Kronecker commutativeSemiring using (sum-combine)
open import Matrix.Determinant R using (det-cong)
open import Algebra.FiniteFree R
open import Algebra.FreeAlgebraNormProduct R
open import Algebra.FreeAlgebraNormBlock
import Algebra.FiniteFree
import Algebra.FreeAlgebraNormProduct
import Matrix.Base

module _ {n : ℕ} (TB : Table n) where

  B : CommutativeRing c ℓ
  B = algebraRing TB

  private
    module B = CommutativeRing B
    module FB = Algebra.FiniteFree B
    module PB = Algebra.FreeAlgebraNormProduct B
    module BM = Matrix.Base B.semiring

  -- The regular representation of B.
  regular : Representation n B R
  regular = record
    { φ = M TB
    ; φ-cong = M-cong TB
    ; φ-+ = M-+ TB
    ; φ-* = M-mul TB
    ; φ-1 = M-one TB
    }

  open Blocks regular using (Φ; Φ-cong; φ-0)

  module _ {m : ℕ} (TA : FB.Table m) where

    lift : El (m ℕ.* n) → Fin m → El n
    lift x i k = x (combine i k)

    flatten : (Fin m → El n) → El (m ℕ.* n)
    flatten v z = v (proj₁ (remQuot {m} n z)) (proj₂ (remQuot {m} n z))

    private
      lift-flatten : ∀ v i k → lift (flatten v) i k ≈ v i k
      lift-flatten v i k = reflexive (P.cong (λ p → v (proj₁ p) (proj₂ p)) (remQuot-combine i k))

      flatten-cong : {v w : Fin m → El n} → (∀ i k → v i k ≈ w i k) → ∀ z → flatten v z ≈ flatten w z
      flatten-cong e z = e _ _

      _∘ᴬ_ : (Fin m → El n) → (Fin m → El n) → Fin m → El n
      _∘ᴬ_ = FB._⊙_ TA

      _⋆_ : El (m ℕ.* n) → El (m ℕ.* n) → El (m ℕ.* n)
      x ⋆ y = flatten (lift x ∘ᴬ lift y)

      blocks : El (m ℕ.* n) → Matrix (m ℕ.* n) (m ℕ.* n)
      blocks x = Φ (FB.M TA (lift x))

      sum-at : ∀ {p} (f : Fin p → El n) k → BM.sum f k ≈ sum {p} (λ t → f t k)
      sum-at {zero} f k = refl
      sum-at {suc p} f k = +-congˡ (sum-at (λ t → f (suc t)) k)

      ⋆-matrix : ∀ x y z → (x ⋆ y) z ≈ sum {m ℕ.* n} (λ w → blocks x z w * y w)
      ⋆-matrix x y z = begin
        BM.sum (λ j → FB.M TA (lift x) i j B.* lift y j) k
          ≈⟨ sum-at (λ j → FB.M TA (lift x) i j B.* lift y j) k ⟩
        sum {m} (λ j → sum {n} (λ l → M TB (FB.M TA (lift x) i j) k l * y (combine j l)))
          ≈⟨ sum-cong-≋ {m} (λ j → sum-cong-≋ {n} (λ l → *-congʳ (reflexive (P.sym
               (P.cong (λ p → M TB (FB.M TA (lift x) i (proj₁ p)) k (proj₂ p)) (remQuot-combine j l)))))) ⟩
        sum {m} (λ j → sum {n} (λ l → blocks x z (combine j l) * y (combine j l)))
          ≈⟨ sum-combine m (λ w → blocks x z w * y w) ⟨
        sum {m ℕ.* n} (λ w → blocks x z w * y w) ∎
        where
        i = proj₁ (remQuot {m} n z)
        k = proj₂ (remQuot {m} n z)

      e : Fin (m ℕ.* n) → El (m ℕ.* n)
      e j i = I i j

      ⋆-column : ∀ x z w → (x ⋆ e w) z ≈ blocks x z w
      ⋆-column x z w = trans (⋆-matrix x (e w) z) (·-identityʳ (blocks x) z w)

      ⋆-cong : ∀ {a a′ b b′ : El (m ℕ.* n)} → (∀ i → a i ≈ a′ i) → (∀ i → b i ≈ b′ i) → ∀ z → (a ⋆ b) z ≈ (a′ ⋆ b′) z
      ⋆-cong f g = flatten-cong (PB.⊙-cong TA (λ i k → f (combine i k)) (λ i k → g (combine i k)))

      ⋆-comm : ∀ a b z → (a ⋆ b) z ≈ (b ⋆ a) z
      ⋆-comm a b = flatten-cong (PB.⊙-comm TA (lift a) (lift b))

      ⋆-linear : ∀ x y z → (x ⋆ y) z ≈ sum {m ℕ.* n} (λ w → x w * (e w ⋆ y) z)
      ⋆-linear x y z = begin
        (x ⋆ y) z                                  ≈⟨ ⋆-comm x y z ⟩
        (y ⋆ x) z                                  ≈⟨ ⋆-matrix y x z ⟩
        sum {m ℕ.* n} (λ w → blocks y z w * x w)    ≈⟨ sum-cong-≋ {m ℕ.* n} (λ w → trans (*-comm _ _)
             (*-congˡ (sym (trans (⋆-comm (e w) y z) (⋆-column y z w))))) ⟩
        sum {m ℕ.* n} (λ w → x w * (e w ⋆ y) z)     ∎

      ⋆-assoc : ∀ a b d z → ((a ⋆ b) ⋆ d) z ≈ (a ⋆ (b ⋆ d)) z
      ⋆-assoc a b d = flatten-cong λ i k → begin
        (lift (flatten (lift a ∘ᴬ lift b)) ∘ᴬ lift d) i k
          ≈⟨ PB.⊙-cong TA (lift-flatten (lift a ∘ᴬ lift b)) (λ _ _ → refl) i k ⟩
        ((lift a ∘ᴬ lift b) ∘ᴬ lift d) i k
          ≈⟨ PB.⊙-assoc TA (lift a) (lift b) (lift d) i k ⟩
        (lift a ∘ᴬ (lift b ∘ᴬ lift d)) i k
          ≈⟨ PB.⊙-cong TA (λ _ _ → refl) (lift-flatten (lift b ∘ᴬ lift d)) i k ⟨
        (lift a ∘ᴬ lift (flatten (lift b ∘ᴬ lift d))) i k ∎

      u : El (m ℕ.* n)
      u = flatten (FB.Table.one TA)

      ⋆-identity : ∀ a z → (u ⋆ a) z ≈ a z
      ⋆-identity a z = trans (flatten-cong (λ i k → trans
          (PB.⊙-cong TA (lift-flatten (FB.Table.one TA)) (λ _ _ → refl) i k)
          (PB.⊙-identityˡ TA (lift a) i k)) z)
        (reflexive (P.cong a (combine-remQuot {m} n z)))
        where open import Data.Fin.Properties using (combine-remQuot)

      module Flat = Product _⋆_ u ⋆-cong ⋆-linear ⋆-comm ⋆-assoc ⋆-identity

    -- A over R, in the product basis.
    tower : Table (m ℕ.* n)
    tower = Flat.table

    tower-⊙ : ∀ x y z → _⊙_ tower x y z ≈ flatten (FB._⊙_ TA (lift x) (lift y)) z
    tower-⊙ = Flat.table-⊙

    M-tower : ∀ x → M tower x ≋ Φ (FB.M TA (lift x))
    M-tower x z w = trans (Flat.table-M x z w) (⋆-column x z w)

    norm-tower : ∀ x → norm tower x ≈ norm TB (FB.norm TA (lift x))
    norm-tower x = trans (det-cong {M = M tower x} {N = Φ (FB.M TA (lift x))} (M-tower x))
      (det-blocks regular (FB.M TA (lift x)))

    private
      trace-sum : ∀ {p} (f : Fin p → El n) → sum {p} (λ i → trace TB (f i)) ≈ trace TB (BM.sum f)
      trace-sum {zero} f = sym (trans (sum-cong-≋ {n} (λ k → φ-0 k k)) (Matrix.Base.sum-zero semiring n))
      trace-sum {suc p} f = trans (+-congˡ (trace-sum (λ t → f (suc t)))) (sym (trace-+ TB (f zero) _))

    trace-tower : ∀ x → trace tower x ≈ trace TB (FB.trace TA (lift x))
    trace-tower x = begin
      sum {m ℕ.* n} (λ z → M tower x z z)
        ≈⟨ sum-cong-≋ {m ℕ.* n} (λ z → M-tower x z z) ⟩
      sum {m ℕ.* n} (λ z → Φ (FB.M TA (lift x)) z z)
        ≈⟨ sum-combine m (λ z → Φ (FB.M TA (lift x)) z z) ⟩
      sum {m} (λ i → sum {n} (λ k → Φ (FB.M TA (lift x)) (combine i k) (combine i k)))
        ≈⟨ sum-cong-≋ {m} (λ i → sum-cong-≋ {n} (λ k → reflexive
             (P.cong (λ p → M TB (FB.M TA (lift x) (proj₁ p) (proj₁ p)) (proj₂ p) (proj₂ p)) (remQuot-combine i k)))) ⟩
      sum {m} (λ i → trace TB (FB.M TA (lift x) i i))
        ≈⟨ trace-sum (λ i → FB.M TA (lift x) i i) ⟩
      trace TB (FB.trace TA (lift x)) ∎
