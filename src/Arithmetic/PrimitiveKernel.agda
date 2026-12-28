{-# OPTIONS --safe --without-K #-}
-- Primitive kernel vectors of rectangular integer matrices.
--
-- If B is a t × s integer matrix with t < s, there is x ∈ ℤˢ with B x = 0 whose coordinates have no
-- common divisor other than ±1: any d dividing every xᵢ divides 1.
-- Proof. Smith form U B V = D has an all-zero column j (a diagonal t × s matrix has at most t
-- nonzero columns). Put x = V eⱼ. Then B x = U⁻¹ D eⱼ = 0, and V⁻¹ x = eⱼ, so a common divisor of
-- the xᵢ divides the j-th entry 1 of eⱼ.
-- Reference: Smith normal form over a principal ideal domain, e.g. Newman, Integral Matrices, Ch. II;
-- the argument is the standard "unused column" step of the Smith decomposition. Constructive.
module Arithmetic.PrimitiveKernel where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; s≤s; z≤n)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Integer.Divisibility.Signed using (_∣_; divides)
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality as E using (_≡_; refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing)
open import Matrix.IdentityBlocks (CommutativeRing.semiring ZP.+-*-commutativeRing) using (I-same)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (Invertible; inverse; left; right; Equivalent)
open import Matrix.Corner ZP.+-*-commutativeRing using (corner)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; smith; ∣-sum)
open import Integer.Operations using ()
open import Data.Integer.Divisibility.Signed using (∣n⇒∣m*n)

-- A Smith matrix with fewer rows than columns has a zero column.
zero-column : ∀ {m n} {D : Matrix m n} → Smith D → m < n → ∃ λ j → ∀ i → D i j ≡ + 0
zero-column (no-rows D) (s≤s _) = zero , λ ()
zero-column (no-cols D) ()
zero-column (zeros D z) (s≤s _) = zero , λ i → z i zero
zero-column (pivot d D e dv sm) (s≤s lt) with zero-column sm lt
... | j , h = suc j , λ { zero → trans (e zero (suc j)) refl ; (suc i) → trans (e (suc i) (suc j)) (h i) }

-- x is a primitive kernel vector of B.
record Primitive {t s} (B : Matrix t s) : Set where
  field
    vector : Fin s → ℤ
    kernel : ∀ i → sum (λ l → B i l ℤ.* vector l) ≡ + 0
    common-divisor : ∀ d → (∀ l → d ∣ vector l) → d ∣ + 1

-- B·V = U⁻¹ · (U·B·V).
recover : ∀ {m n} (B : Matrix m n) (U : Matrix m m) (V : Matrix n n) (LI : Invertible U) →
  B · V ≋ inverse LI · (U · B · V)
recover B U V LI = ≋-sym (≋-trans (≋-sym (·-assoc (inverse LI) (U · B) V))
  (·-cong (≋-trans (≋-sym (·-assoc (inverse LI) U B)) (≋-trans (·-cong (left LI) ≋-refl) (·-identityˡ B))) ≋-refl))

primitive-kernel : ∀ {t s} (B : Matrix t s) → t < s → Primitive B
primitive-kernel {t} {s} B lt = record { vector = λ l → V l j ; kernel = ker ; common-divisor = prim }
  where
  r = smith B
  open Result r renaming (D to Dm)
  module E′ = Equivalent equivalent
  U = E′.left-factor
  V = E′.right-factor
  cert = E′.certificate
  LI = E′.left-invertible
  RI = E′.right-invertible
  zc = zero-column normal lt
  j = proj₁ zc
  hj = proj₂ zc
  Ui = inverse LI
  Vi = inverse RI
  ker : ∀ i → sum (λ l → B i l ℤ.* V l j) ≡ + 0
  ker i = trans (recover B U V LI i j) (trans (sum-cong-≋ {t} (λ k → cong (Ui i k ℤ.*_) (cert k j))) (Matrix-zero i))
    where
    Matrix-zero : ∀ i → sum {t} (λ k → Ui i k ℤ.* Dm k j) ≡ + 0
    Matrix-zero i = trans (sum-cong-≋ {t} (λ k → trans (cong (Ui i k ℤ.*_) (hj k)) (ZP.*-zeroʳ (Ui i k)))) (sum-zero t)
  prim : ∀ d → (∀ l → d ∣ V l j) → d ∣ + 1
  prim d h = E.subst (d ∣_) (trans (left RI j j) (I-same j)) (∣-sum d (λ l → Vi j l ℤ.* V l j) (λ l → ∣n⇒∣m*n (Vi j l) (h l)))
