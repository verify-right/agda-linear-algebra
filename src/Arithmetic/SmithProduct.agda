{-# OPTIONS --safe --without-K #-}
-- Smith prefixes are supermultiplicative under matrix products (over ℤ).
--
-- For integer matrices A (m × n), B (n × l) and k ≤ m, l, write gₖ(X) for the product of the first k
-- Smith factors of X, i.e. the gcd of its k × k minors (`Integer.SmithDivisors`). Then
--   gₖ(A) · gₖ(B) ∣ gₖ(AB)                                                    (`prefix-mul`)
-- because every k × k minor of AB is a sum of products of k × k minors of A and of B (Cauchy–Binet,
-- `Matrix.Compound.minor-product`). Taking p-adic valuations: the sum of the k smallest invariants of AB is
-- at least the sum of those of A plus those of B. For lattices L₁ ⊇ L₂ ⊇ L₃ in ℚⁿ with transition matrices
-- A, B this is one family of inequalities of the relative-position triangle [BKF] §1.5.4 Lemma 8
-- (Cornut–Peche Irissarry); the dominance statement over a DVR is not proved here.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Ch. I §2 (Binet–Cauchy formula).
module Arithmetic.SmithProduct where

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Divisibility.Signed using (_∣_; ∣n⇒∣m*n; ∣-trans; *-monoʳ-∣; *-monoˡ-∣)
open import Data.Vec.Base using (Vec; map; tabulate; lookup)
open import Data.Vec.Properties using (tabulate-∘; lookup∘tabulate; tabulate∘lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.Determinant Z.+-*-commutativeRing using (det; det-cong; box) renaming (D to determinant)
open import Matrix.CauchyBinet Z.+-*-commutativeRing using (restrict; increasing-weight)
import Matrix.Compound Z.+-*-commutativeRing as C
open import Integer.Smith using (Result)
open import Integer.SmithPrefix using (prefix; box-div)
open import Integer.SmithDivisors using (Divides; module Divisors) renaming (minor to sminor)

-- The compound-matrix minor on words is the determinant of the selected submatrix.
bridge : ∀ {m n d} (A : Matrix m n) (I : Vec (Fin m) d) (J : Vec (Fin n) d) →
         C.minor A I J ≡ det (sminor A (lookup I) (lookup J))
bridge {d = d} A I J =
  trans (cong (λ W → determinant (map (λ i → restrict J (A i)) W)) (sym (tabulate∘lookup I)))
  (trans (cong determinant (sym (tabulate-∘ (λ i → restrict J (A i)) (lookup I))))
         (det-cong {d} (λ u v → refl)))

module _ {m n l} {A : Matrix m n} {B : Matrix n l} (rA : Result A) (rB : Result B) (rAB : Result (A · B)) where
  private
    module DA = Divisors rA
    module DB = Divisors rB
    module DAB = Divisors rAB
    nA = Result.normal rA
    nB = Result.normal rB
    nAB = Result.normal rAB

  prefix-mul : ∀ k → k ≤ m → k ≤ l → (+ prefix nA k * + prefix nB k) ∣ + prefix nAB k
  prefix-mul k p q = DAB.greatest p q _ div
    where
    div : Divides (A · B) k (+ prefix nA k * + prefix nB k)
    div i j = subst (_ ∣_) (trans (sym (C.minor-product A B (tabulate i) (tabulate j))) (trans (bridge (A · B) (tabulate i) (tabulate j))
                (det-cong (λ u v → cong₂′ (lookup∘tabulate i u) (lookup∘tabulate j v)))))
      (box-div _ _ λ S → ∣n⇒∣m*n (increasing-weight S)
        (pres (subst (_ ∣_) (sym (bridge A (tabulate i) S)) (DA.divides k _ _))
                  (subst (_ ∣_) (sym (bridge B S (tabulate j))) (DB.divides k _ _))))
      where
      pres : ∀ {a b c d} → a ∣ b → c ∣ d → a * c ∣ b * d
      pres {a} {b} {c} {d} h₁ h₂ = ∣-trans (*-monoˡ-∣ c h₁) (*-monoʳ-∣ b h₂)
      cong₂′ : ∀ {a a′ b b′} → a ≡ a′ → b ≡ b′ → (A · B) a b ≡ (A · B) a′ b′
      cong₂′ refl refl = refl
