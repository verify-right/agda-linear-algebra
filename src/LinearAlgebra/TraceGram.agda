{-# OPTIONS --safe --without-K #-}
open import Data.Nat.Base using (ℕ)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.TraceGram {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (ring : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (σ : A → A) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b)
  (f : ℕ) where
open import Algebra.Bundles using (CommutativeRing)
private
  R : CommutativeRing _ _
  R = record { isCommutativeRing = ring }
open CommutativeRing R hiding (refl; sym; trans; ring; zero)
open import Data.Nat.Base using (suc)
open import Data.Fin.Base using (Fin; zero; toℕ)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Data.Fin.Base using () renaming (suc to s)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; sum; sum-cong-≋; *-distribʳ-sum; delta-right)
open import LinearAlgebra.SquareInverse R using (left⇒right)
open import LinearAlgebra.CyclicTrace ring σ σ0 σ1 add mul
open Orbit f
open import LinearAlgebra.TraceDual ring σ σ0 σ1 add mul f

Independent : ∀ {m} → (Fin m → A) → Set
Independent {m} b = ∀ (u v : Fin m → A) → (∀ i → Fixed (u i)) → (∀ i → Fixed (v i)) →
  sum (λ i → b i * u i) ≡ sum (λ i → b i * v i) → ∀ i → u i ≡ v i

private
  fixed-I : ∀ {m} (i j : Fin m) → Fixed (I i j)
  fixed-I zero zero = σ1
  fixed-I zero (s j) = σ0
  fixed-I (s i) zero = σ0
  fixed-I (s i) (s j) = fixed-I i j

  tr-zero : ∀ n → tr n 0# ≡ 0#
  tr-zero Data.Nat.Base.zero = refl
  tr-zero (suc n) = trans (+-identityˡ _) (trans (cong (tr n) σ0) (tr-zero n))

  tr-sum : ∀ {k} (v : Fin k → A) → Tr (sum v) ≡ sum (λ i → Tr (v i))
  tr-sum {Data.Nat.Base.zero} v = tr-zero (suc f)
  tr-sum {suc k} v = trans (tr-add (suc f) (v zero) _)
    (cong (Tr (v zero) +_) (tr-sum (λ i → v (s i))))

module Basis (period : ∀ x → pow (suc f) x ≡ x) (sep : C.Separates zero)
  {m} (b : Fin m → A) (B : Spanning b) (ind : Independent b) where
  open Reconstruction sep b B public
  open Spanning B

  gram inverse : Matrix m m
  gram i j = Tr (b i * b j)
  inverse i j = coord (dual i) j

  gram-fixed : ∀ i j → Fixed (gram i j)
  gram-fixed i j = trace-fixed (suc f) _ (period _)

  inverse-fixed : ∀ i j → Fixed (inverse i j)
  inverse-fixed i j = scalar _ j

  biorthogonal : ∀ i j → Tr (dual i * b j) ≡ I i j
  biorthogonal i j = ind (λ l → Tr (dual l * b j)) (λ l → I l j)
    (λ l → trace-fixed (suc f) _ (period _)) (λ l → fixed-I l j)
    (trans (reconstruct (b j)) (sym (delta-right j b))) i

  private
    pair : ∀ a x → Tr (a * x) ≡ sum (λ l → coord a l * Tr (b l * x))
    pair a x = trans (cong Tr (trans (cong (_* x) (sym (expand a)))
      (*-distribʳ-sum x (λ i → b i * coord a i))))
      (trans (tr-sum (λ i → b i * coord a i * x))
        (sum-cong-≋ {n = m} (λ i → trans
          (cong Tr (trans (cong (_* x) (*-comm (b i) (coord a i))) (*-assoc _ _ _)))
          (tr-scale (suc f) (scalar a i) (b i * x)))))

  left : inverse · gram ≋ I
  left i j = trans (sym (pair (dual i) (b j))) (biorthogonal i j)

  right : gram · inverse ≋ I
  right = left⇒right gram inverse left
