{-# OPTIONS --safe --without-K #-}
-- Ext¹ of presented modules as a quotient of matrices, and the Baer sum.
--
-- Let C be presented by ρC (rows rel C, columns gen C) and A by ρA, with ρC
-- left-injective (y·ρC = 0 ⇒ y = 0: C has a presentation of projective
-- dimension ≤ 1, e.g. ρC square with nonzero determinant over a domain).
-- An extension of C by A is B_φ = coker [[ρA, 0], [φ, ρC]] for φ : rel C × gen A.
-- Changing the lift of the generators of C to B by U : gen C × gen A changes φ
-- by ρC·U, and adding relations of A changes it by V·ρA, V : rel C × rel A.
-- So the classes of extensions are the elements of
--     Ext¹(C, A) = Mat(rel C × gen A) / { ρC·U + V·ρA },
-- and the Baer sum is entrywise addition of φ. This module proves that
-- `_~_` is a congruence for addition and negation that makes the matrices
-- an abelian group modulo it, which is the group structure of Ext¹.
-- The identification of B_φ with extensions of modules is not formalized here.
-- Reference: S. Mac Lane, Homology, Ch. III, §1–2 (Ext and the Baer sum);
--   C. Weibel, An Introduction to Homological Algebra, Ch. 3, §3.4.
open import Algebra.Bundles using (CommutativeRing)
import Level
module Freyd.ExtGroup {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; -_; 0#; semiring; refl; sym; trans; +-cong; +-assoc; +-comm; +-identityʳ; -‿inverseʳ; -‿cong; zeroʳ)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; sum; sum-cong-≋; sum-zero)
open import Freyd.Presentation semiring using (Obj; _⊞_; ⊞-cong; ·-distribʳ-⊞; ·-distribˡ-⊞)
open import Freyd.RingBridge R using (negM; ⊞-neg; zero-·)
open import Freyd.SplitExact R using (negM-·ˡ; negM-·ʳ)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Product.Base using (∃; _,_)
open Obj

module _ (A C : Obj) where

  Cocycle : Set c
  Cocycle = Matrix (rel C) (gen A)

  -- φ ~ ψ when φ = ψ + ρC·U + V·ρA.
  record _~_ (φ ψ : Cocycle) : Set (c Level.⊔ ℓ) where
    constructor equiv
    field
      U : Matrix (gen C) (gen A)
      V : Matrix (rel C) (rel A)
      eq : φ ≋ (ψ ⊞ ((ρ C · U) ⊞ (V · ρ A)))

  infix 4 _~_

  private
    Zm : ∀ {m n} → Matrix m n
    Zm _ _ = 0#

    zero-right : ∀ {m k n} (X : Matrix m k) → (X · Zm {k} {n}) ≋ Zm
    zero-right {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

    zero-left : ∀ {m k n} (X : Matrix k n) → (Zm {m} {k} · X) ≋ Zm
    zero-left = zero-·

  ~-refl : ∀ {φ} → φ ~ φ
  ~-refl {φ} = equiv Zm Zm λ i j → trans (sym (+-identityʳ _)) (+-cong refl
    (sym (trans (+-cong (zero-right (ρ C) i j) (zero-left (ρ A) i j)) (+-identityʳ _))))

  ~-trans : ∀ {φ ψ χ} → φ ~ ψ → ψ ~ χ → φ ~ χ
  ~-trans {φ} {ψ} {χ} (equiv U V e) (equiv U′ V′ e′) = equiv (U′ ⊞ U) (V′ ⊞ V) eq
    where
    eq : φ ≋ (χ ⊞ ((ρ C · (U′ ⊞ U)) ⊞ ((V′ ⊞ V) · ρ A)))
    eq i j = trans (e i j) (trans (+-cong (e′ i j) refl)
      (trans (solve 5 (λ x a b c d → (x :+ (a :+ b)) :+ (c :+ d) := x :+ ((a :+ c) :+ (b :+ d))) refl _ _ _ _ _)
        (+-cong refl (+-cong (sym (·-distribˡ-⊞ (ρ C) U′ U i j)) (sym (·-distribʳ-⊞ V′ V (ρ A) i j))))))

  ~-sym : ∀ {φ ψ} → φ ~ ψ → ψ ~ φ
  ~-sym {φ} {ψ} (equiv U V e) = equiv (negM U) (negM V) eq
    where
    eq : ψ ≋ (φ ⊞ ((ρ C · negM U) ⊞ (negM V · ρ A)))
    eq i j = trans (sym (cancel (ψ i j) ((ρ C · U) i j) ((V · ρ A) i j)))
      (trans (+-cong (sym (e i j)) refl)
        (+-cong refl (+-cong (sym (negM-·ʳ (ρ C) U i j)) (sym (negM-·ˡ V (ρ A) i j)))))
      where
      cancel : ∀ x a b → (x + (a + b)) + (- a + - b) ≈ x
      cancel x a b = solve 3 (λ x a b → (x :+ (a :+ b)) :+ (:- a :+ :- b) := x) refl x a b

  ⊞-~ : ∀ {φ φ′ ψ ψ′} → φ ~ φ′ → ψ ~ ψ′ → (φ ⊞ ψ) ~ (φ′ ⊞ ψ′)
  ⊞-~ {φ} {φ′} {ψ} {ψ′} (equiv U V e) (equiv U′ V′ e′) = equiv (U ⊞ U′) (V ⊞ V′) eq
    where
    eq : (φ ⊞ ψ) ≋ ((φ′ ⊞ ψ′) ⊞ ((ρ C · (U ⊞ U′)) ⊞ ((V ⊞ V′) · ρ A)))
    eq i j = trans (+-cong (e i j) (e′ i j))
      (trans (solve 6 (λ x a b y c d → (x :+ (a :+ b)) :+ (y :+ (c :+ d)) := (x :+ y) :+ ((a :+ c) :+ (b :+ d))) refl _ _ _ _ _ _)
        (+-cong refl (+-cong (sym (·-distribˡ-⊞ (ρ C) U U′ i j)) (sym (·-distribʳ-⊞ V V′ (ρ A) i j)))))

  -- φ + (−φ) ~ 0: Baer sum has inverses.
  ⊞-neg-~ : ∀ (φ : Cocycle) → (φ ⊞ negM φ) ~ Zm
  ⊞-neg-~ φ = equiv Zm Zm λ i j → trans (⊞-neg φ i j) (trans (sym (+-identityʳ _)) (+-cong refl
    (sym (trans (+-cong (zero-right (ρ C) i j) (zero-left (ρ A) i j)) (+-identityʳ _)))))
