{-# OPTIONS --safe --without-K #-}

-- Matrices over a commutative semiring as a category, obtained from vectors.
--
-- Objects are natural numbers and an arrow n → m is an n × m matrix. The
-- vectors `Weights n` form a relative monad on Fin: `pure i` is the i-th unit
-- vector and w >>= K is the row vector w multiplied by K. Its Kleisli category
-- is the category of matrices, so `category` needs no further proof.
--   incidence     sending f : Fin n → Fin m to its 0/1 matrix is a functor;
--   natural-row   an operation on matrices with k columns that commutes with
--                 every left multiplication is right multiplication by one
--                 matrix, its value at I.
-- Commutativity of the product is used only through Probability.Weights.
-- References: T. Altenkirch, J. Chapman, T. Uustalu, Monads need not be
-- endofunctors, 2015, https://doi.org/10.2168/LMCS-11(1:3)2015, for vectors as a
-- relative monad (Example 1.1) with matrices as Kleisli category (Example 2.13);
-- E. Riehl, The Yoneda lemma in the category of matrices, 2020,
-- http://www.math.jhu.edu/~eriehl/matrices.pdf, for natural-row.
open import Algebra.Bundles using (CommutativeSemiring)

module Matrix.Category {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Fin.Base using (Fin; zero)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Probability.Weights R
import Shape.Category as Category
import Shape.Monad as Monad

isRelativeMonad : Monad.IsRelativeMonad {J = Fin} {T = Weights} _≈ʷ_ pure _>>=_
isRelativeMonad = record
  { isEquivalence = record { refl = λ _ → refl ; sym = λ e i → sym (e i) ; trans = λ e e′ i → trans (e i) (e′ i) }
  ; >>=-cong      = λ {_} {_} {w} {v} e h → ·-cong {A = row w} {row v} (λ _ → e) h zero
  ; >>=-identityˡ = bind-pure
  ; >>=-identityʳ = bind-unit
  ; >>=-assoc     = bind-assoc
  }

category : Category.IsCategory {Hom = Matrix} _≋_ I _·_
category = Category.kleisli isRelativeMonad

incidence : Category.IsFunctorial {Hom = λ n m → Fin n → Fin m} {Hom′ = Matrix} {F₀ = λ n → n}
  (λ f g → ∀ i → f i ≡ g i) (λ i → i) (λ f g i → g (f i)) _≋_ I _·_ deterministic
incidence = Category.kleisli-embedding isRelativeMonad

natural-row : ∀ {k j} (φ : ∀ {n} → Matrix n k → Matrix n j) → (∀ {n} {A B : Matrix n k} → A ≋ B → φ A ≋ φ B) →
  (∀ {n m} (A : Matrix n m) (B : Matrix m k) → φ (A · B) ≋ (A · φ B)) → ∀ {n} (A : Matrix n k) → φ A ≋ (A · φ I)
natural-row {j = j} φ φ-cong natural =
  Category.yoneda-presheaf (Category.representable category j) φ φ-cong natural (Category.IsCategory.⨾-identityʳ category)
