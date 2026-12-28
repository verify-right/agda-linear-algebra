{-# OPTIONS --safe --without-K #-}

-- Bilinear maps as tensors with three legs.
--
-- A tensor T of shape a, b, c is the bilinear map Rᵃ × Rᵇ → Rᶜ
--   mul T x y k = Σ_i x_i Σ_j y_j T(i,j,k).
-- For the multiplication of an algebra with a finite basis, T(i,j,k) are the
-- structure constants. No law of the multiplication is assumed here.
--   `mul-injective`          T is determined by mul T
--   `restricts⇒reduces`, `reduces⇒restricts`
--                            S ≥ T if and only if mul T (x , y) = γ (mul S (α x , β y))
--                            for linear maps α, β, γ
--   `embedding⇒restricts`    an algebra homomorphism with a linear left inverse from
--                            the algebra of T to that of S gives S ≥ T
--   `exact⇒algorithm`, `algorithm⇒exact`
--                            T is a sum of r pure tensors if and only if mul T is computed
--                            by r products of a linear form in x and one in y
-- References: V. Strassen, Relative bilinear complexity and matrix multiplication,
-- J. reine angew. Math. 375/376 (1987), https://doi.org/10.1515/crll.1987.375-376.406 ;
-- M. Bläser, Fast Matrix Multiplication, Theory of Computing Graduate Surveys 5
-- (2013), https://doi.org/10.4086/toc.gs.2013.005
open import Algebra.Bundles using (CommutativeSemiring)

module Tensor.Bilinear {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Data.Fin.Base using (Fin; zero)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Level using (_⊔_)
open import Tensor.Decomposition R
open import Tensor.Finite R
open import Tensor.Restriction R

private variable
  a b d e f g r : ℕ

Vector : ℕ → Set c
Vector n = Fin n → Carrier

Tensor₃ : ℕ → ℕ → ℕ → Set c
Tensor₃ a b d = Tensor (a ∷ b ∷ d ∷ [])

mul : Tensor₃ a b d → Vector a → Vector b → Vector d
mul T x y k = sum (λ i → x i * sum (λ j → y j * T (i , j , k , tt)))

-- The linear map x ↦ x · A.
apply : Vector a → Matrix a b → Vector b
apply x A i = sum (λ j → x j * A j i)

dot : Vector a → Vector a → Carrier
dot x u = sum (λ i → x i * u i)

mul-cong : {S T : Tensor₃ a b d} → S ≈ᵗ T → ∀ x y k → mul S x y k ≈ mul T x y k
mul-cong e x y k = sum-cong-≋ λ i → *-cong refl (sum-cong-≋ λ j → *-cong refl (e (i , j , k , tt)))

------------------------------------------------------------------------
-- The bilinear map is the action of two vectors

private
  row : Vector a → Matrix 1 a
  row x _ = x

  insert : Vector a → Vector b → Matrix e d → Maps (1 ∷ 1 ∷ e ∷ []) (a ∷ b ∷ d ∷ [])
  insert x y C = row x ∷ row y ∷ C ∷ []

  act-insert : ∀ (x : Vector a) (y : Vector b) (C : Matrix e d) T k →
    act (insert x y C) T (zero , zero , k , tt) ≈ sum (λ l → C k l * mul T x y l)
  act-insert x y C T k = sym (trans
    (act-sum (C ∷ []) (λ i (l , _) → x i * sum (λ j → y j * T (i , j , l , tt))) (k , tt))
    (sum-cong-≋ λ i → trans (act-scale (C ∷ []) (x i) (λ (l , _) → sum (λ j → y j * T (i , j , l , tt))) (k , tt))
      (*-cong refl (trans (act-sum (C ∷ []) (λ j (l , _) → y j * T (i , j , l , tt)) (k , tt))
        (sum-cong-≋ λ j → act-scale (C ∷ []) (y j) (λ (l , _) → T (i , j , l , tt)) (k , tt))))))

  mul-act : ∀ (x : Vector a) (y : Vector b) (T : Tensor₃ a b d) k → act (insert x y I) T (zero , zero , k , tt) ≈ mul T x y k
  mul-act x y T k = trans (act-insert x y I T k) (delta-left k (mul T x y))

-- Changing the tensor by matrices A, B, C changes the arguments and the value.
mul-transform : ∀ (A : Matrix e a) (B : Matrix f b) (C : Matrix g d) (S : Tensor₃ a b d) x y k →
  mul (act (A ∷ B ∷ C ∷ []) S) x y k ≈ sum (λ l → C k l * mul S (apply x A) (apply y B) l)
mul-transform A B C S x y k = trans (sym (mul-act x y (act (A ∷ B ∷ C ∷ []) S) k))
  (trans (sym (act-comp (insert x y I) (A ∷ B ∷ C ∷ []) S (zero , zero , k , tt)))
    (trans (act-insert (apply x A) (apply y B) (I · C) S k)
      (sum-cong-≋ λ l → *-cong (delta-left k (λ m → C m l)) refl)))

------------------------------------------------------------------------
-- The tensor is determined by the bilinear map

mul-basis : ∀ (T : Tensor₃ a b d) i j k → mul T (I i) (I j) k ≈ T (i , j , k , tt)
mul-basis T i j k = trans (delta-left i (λ i → sum (λ l → I j l * T (i , l , k , tt)))) (delta-left j (λ j → T (i , j , k , tt)))

mul-injective : {S T : Tensor₃ a b d} → (∀ x y k → mul S x y k ≈ mul T x y k) → S ≈ᵗ T
mul-injective {S = S} {T} e (i , j , k , tt) = trans (sym (mul-basis S i j k)) (trans (e (I i) (I j) k) (mul-basis T i j k))

------------------------------------------------------------------------
-- Restriction of tensors is reduction of bilinear maps

record Reduces (S : Tensor₃ a b d) (T : Tensor₃ e f g) : Set (c ⊔ ℓ) where
  constructor reduces
  field
    left   : Matrix e a
    right  : Matrix f b
    output : Matrix g d
    sound  : ∀ x y k → mul T x y k ≈ sum (λ l → output k l * mul S (apply x left) (apply y right) l)

restricts⇒reduces : {S : Tensor₃ a b d} {T : Tensor₃ e f g} → Restricts S T → Reduces S T
restricts⇒reduces {S = S} (restricts (A ∷ B ∷ C ∷ []) p) =
  reduces A B C λ x y k → trans (sym (mul-cong p x y k)) (mul-transform A B C S x y k)

reduces⇒restricts : {S : Tensor₃ a b d} {T : Tensor₃ e f g} → Reduces S T → Restricts S T
reduces⇒restricts {S = S} (reduces A B C p) =
  restricts (A ∷ B ∷ C ∷ []) (mul-injective λ x y k → trans (mul-transform A B C S x y k) (sym (p x y k)))

-- φ x = x · P is multiplicative and x ↦ x · Q is a left inverse of it.
embedding⇒restricts : ∀ (S : Tensor₃ a a a) (T : Tensor₃ b b b) (P : Matrix b a) (Q : Matrix a b) →
  (∀ x y k → apply (mul T x y) P k ≈ mul S (apply x P) (apply y P) k) →
  (∀ x k → apply (apply x P) Q k ≈ x k) → Restricts S T
embedding⇒restricts S T P Q hom inverse = reduces⇒restricts (reduces P P (λ k l → Q l k) λ x y k →
  trans (sym (inverse (mul T x y) k)) (sum-cong-≋ λ l → trans (*-cong (hom x y l) refl) (*-comm _ _)))

------------------------------------------------------------------------
-- Decompositions are bilinear algorithms

record Algorithm (T : Tensor₃ a b d) (r : ℕ) : Set (c ⊔ ℓ) where
  constructor algorithm
  field
    left   : Fin r → Vector a
    right  : Fin r → Vector b
    output : Fin r → Vector d
    sound  : ∀ x y k → mul T x y k ≈ sum (λ m → (dot x (left m) * dot y (right m)) * output m k)

private
  first : Pure (a ∷ b ∷ d ∷ []) → Vector a
  first (u ∷ _) = u
  second : Pure (a ∷ b ∷ d ∷ []) → Vector b
  second (_ ∷ v ∷ _) = v
  third : Pure (a ∷ b ∷ d ∷ []) → Vector d
  third (_ ∷ _ ∷ w ∷ _) = w

  term : ∀ (p : Pure (a ∷ b ∷ d ∷ [])) x y k →
    value (transform (insert x y I) p) (zero , zero , k , tt) ≈ (dot x (first p) * dot y (second p)) * third p k
  term (u ∷ v ∷ w ∷ []) x y k = trans (*-cong refl (*-cong refl (trans (*-identityʳ _) (delta-left k w)))) (sym (*-assoc _ _ _))

  mul-eval : ∀ (t : Fin r → Pure (a ∷ b ∷ d ∷ [])) x y k →
    mul (eval t) x y k ≈ sum (λ m → (dot x (first (t m)) * dot y (second (t m))) * third (t m) k)
  mul-eval t x y k = trans (sym (mul-act x y (eval t) k)) (trans (sym (act-law (insert x y I) t (zero , zero , k , tt)))
    (sum-cong-≋ λ m → term (t m) x y k))

exact⇒algorithm : {T : Tensor₃ a b d} → Exact T r → Algorithm T r
exact⇒algorithm (exact t p) = algorithm (λ m → first (t m)) (λ m → second (t m)) (λ m → third (t m))
  λ x y k → trans (sym (mul-cong p x y k)) (mul-eval t x y k)

algorithm⇒exact : {T : Tensor₃ a b d} → Algorithm T r → Exact T r
algorithm⇒exact (algorithm u v w p) = exact t (mul-injective λ x y k → trans (mul-eval t x y k) (sym (p x y k)))
  where t = λ m → u m ∷ v m ∷ w m ∷ []
