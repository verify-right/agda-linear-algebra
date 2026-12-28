{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)

-- The canonical ring homomorphism ℤ → R (the initial ring), given by
-- n ↦ n·1 and -[1+ n] ↦ -((n+1)·1), and the transport of an integer matrix
-- identity along it.
module Arithmetic.IntegerTransport {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R renaming (Carrier to A) hiding (zero)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ℤP
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid

fromℕ : ℕ → A
fromℕ zero = 0#
fromℕ (suc n) = 1# + fromℕ n

fromℤ : ℤ → A
fromℤ (+ n) = fromℕ n
fromℤ -[1+ n ] = - fromℕ (suc n)

fromℕ-+ : ∀ m n → fromℕ (m ℕ.+ n) ≈ fromℕ m + fromℕ n
fromℕ-+ zero n = sym (+-identityˡ _)
fromℕ-+ (suc m) n = trans (+-congˡ (fromℕ-+ m n)) (sym (+-assoc _ _ _))

fromℕ-* : ∀ m n → fromℕ (m ℕ.* n) ≈ fromℕ m * fromℕ n
fromℕ-* zero n = sym (zeroˡ _)
fromℕ-* (suc m) n = trans (fromℕ-+ n (m ℕ.* n))
  (trans (+-congˡ (fromℕ-* m n)) (solve 2 (λ x y → x :+ y :* x := (con (ℤ.+ 1) :+ y) :* x) refl (fromℕ n) (fromℕ m)))

fromℤ-⊖ : ∀ m n → fromℤ (m ℤ.⊖ n) ≈ fromℕ m - fromℕ n
fromℤ-⊖ m zero = solve 1 (λ x → x := x :+ :- con (ℤ.+ 0)) refl (fromℕ m)
fromℤ-⊖ zero (suc n) = solve 1 (λ x → :- x := con (ℤ.+ 0) :+ :- x) refl (fromℕ (suc n))
fromℤ-⊖ (suc m) (suc n) = trans (P.subst (λ z → fromℤ z ≈ fromℕ m - fromℕ n) (P.sym (ℤP.[1+m]⊖[1+n]≡m⊖n m n)) (fromℤ-⊖ m n))
  (solve 2 (λ x y → x :+ :- y := (con (ℤ.+ 1) :+ x) :+ :- (con (ℤ.+ 1) :+ y)) refl (fromℕ m) (fromℕ n))

fromℤ-+ : ∀ i j → fromℤ (i ℤ.+ j) ≈ fromℤ i + fromℤ j
fromℤ-+ (+ m) (+ n) = fromℕ-+ m n
fromℤ-+ (+ m) -[1+ n ] = fromℤ-⊖ m (suc n)
fromℤ-+ -[1+ m ] (+ n) = trans (fromℤ-⊖ n (suc m))
  (solve 2 (λ x y → x :+ :- y := :- y :+ x) refl (fromℕ n) (fromℕ (suc m)))
fromℤ-+ -[1+ m ] -[1+ n ] = trans (-‿cong (+-congˡ (+-congˡ (fromℕ-+ m n))))
  (solve 2 (λ x y → :- (con (ℤ.+ 1) :+ (con (ℤ.+ 1) :+ (x :+ y))) := :- (con (ℤ.+ 1) :+ x) :+ :- (con (ℤ.+ 1) :+ y)) refl (fromℕ m) (fromℕ n))

fromℤ-neg : ∀ z → fromℤ (ℤ.- z) ≈ - fromℤ z
fromℤ-neg (+ zero) = sym (solve 0 (:- con (ℤ.+ 0) := con (ℤ.+ 0)) refl)
fromℤ-neg (+ suc n) = refl
fromℤ-neg -[1+ n ] = sym (solve 1 (λ x → :- (:- x) := x) refl (fromℕ (suc n)))

private
  sign : ∀ z → (Σ ℕ λ m → z ≡ + m) ⊎ (Σ ℕ λ m → z ≡ ℤ.- (+ m))
  sign (+ m) = inj₁ (m , P.refl)
  sign -[1+ m ] = inj₂ (suc m , P.refl)

  pos* : ∀ m n → fromℤ (+ m ℤ.* + n) ≈ fromℕ m * fromℕ n
  pos* m n = P.subst (λ z → fromℤ z ≈ fromℕ m * fromℕ n) (ℤP.pos-* m n) (fromℕ-* m n)

  neg* : ∀ a b → fromℤ (ℤ.- (+ a) ℤ.* + b) ≈ - (fromℕ a * fromℕ b)
  neg* a b = P.subst (λ z → fromℤ z ≈ - (fromℕ a * fromℕ b)) (ℤP.neg-distribˡ-* (+ a) (+ b)) (trans (fromℤ-neg (+ a ℤ.* + b)) (-‿cong (pos* a b)))

  *neg : ∀ a b → fromℤ (+ a ℤ.* ℤ.- (+ b)) ≈ - (fromℕ a * fromℕ b)
  *neg a b = P.subst (λ z → fromℤ z ≈ - (fromℕ a * fromℕ b)) (ℤP.neg-distribʳ-* (+ a) (+ b)) (trans (fromℤ-neg (+ a ℤ.* + b)) (-‿cong (pos* a b)))

  negneg : ∀ a b → fromℤ (ℤ.- (+ a) ℤ.* ℤ.- (+ b)) ≈ fromℕ a * fromℕ b
  negneg a b = P.subst (λ z → fromℤ z ≈ fromℕ a * fromℕ b) (P.sym eq) (pos* a b)
    where eq = P.trans (P.sym (ℤP.neg-distribˡ-* (+ a) (ℤ.- (+ b)))) (P.trans (P.cong ℤ.-_ (P.sym (ℤP.neg-distribʳ-* (+ a) (+ b)))) (ℤP.neg-involutive _))

fromℤ-* : ∀ i j → fromℤ (i ℤ.* j) ≈ fromℤ i * fromℤ j
fromℤ-* i j with sign i | sign j
... | inj₁ (a , P.refl) | inj₁ (b , P.refl) = pos* a b
... | inj₁ (a , P.refl) | inj₂ (b , P.refl) = trans (*neg a b)
  (trans (sym (solve 2 (λ x y → x :* :- y := :- (x :* y)) refl (fromℕ a) (fromℕ b))) (*-congˡ (sym (fromℤ-neg (+ b)))))
... | inj₂ (a , P.refl) | inj₁ (b , P.refl) = trans (neg* a b)
  (trans (sym (solve 2 (λ x y → :- x :* y := :- (x :* y)) refl (fromℕ a) (fromℕ b))) (*-congʳ (sym (fromℤ-neg (+ a)))))
... | inj₂ (a , P.refl) | inj₂ (b , P.refl) = trans (negneg a b)
  (trans (sym (solve 2 (λ x y → :- x :* :- y := x :* y) refl (fromℕ a) (fromℕ b)))
    (*-cong (sym (fromℤ-neg (+ a))) (sym (fromℤ-neg (+ b)))))
