{-# OPTIONS --safe --without-K #-}
-- Rational rank retention in OpenAI, Arithmetic tensor geometry, Theorem 2.1.
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6
-- Project onto the columns of B. For P = C (Cᵀ C)⁻¹ Cᵀ we only need
-- Cᵀ P = Cᵀ and tr P = s. Thus ⟨P,B⟩ = tr B and ‖P‖² = tr P.
-- Subtracting the expansions of ‖I − B‖² and ‖P − B‖² gives r − s.
module Matrix.KernelRetention where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃; _,_; _×_)
open import Data.Vec.Base using (tabulate)
open import Data.Vec.Properties using (lookup∘tabulate)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _-_; -_; _*_; _≤_)
import Data.Rational.Properties as Q
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Arithmetic.RationalRank using (Rank; module Rank)
open import Arithmetic.RationalRankFactor using (factor; right-inverse; I-diag)
open import Algebra.RationalAMGM using (ν; qsum; qsum-cong)
open import Algebra.RationalOrder using (square-nonneg)
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing)
  using (Matrix; _·_; _≋_; I; _ᵀ; ∑-comm; ·-assoc; ·-cong; ·-identityˡ; ·-identityʳ)
open import Matrix.GramProjector Q.+-*-commutativeRing using (gram; ᵀ-·)
open import Matrix.GramPositiveInstances using (module ℚ-gram)
open import Matrix.Determinant Q.+-*-commutativeRing using (det; det-mul; det-cong)
open import Matrix.MinorEnergy using (ones)
open import Matrix.FrobeniusTriangle using (frob; ip; qsum2-cong; qsum2-nonneg; frob-add)

private
  variable r s : ℕ

  tr : Matrix r r → ℚ
  tr A = qsum (λ i → A i i)


  trace-I : ∀ n → tr (I {n}) ≡ ν n
  trace-I n = trans (qsum-cong {s = n} (λ i → I-diag i)) (ones n)

  cyclic : (A : Matrix r s) (D : Matrix s r) → tr (A · D) ≡ tr (D · A)
  cyclic A D = trans (∑-comm (λ i j → A i j * D j i))
    (qsum-cong (λ j → qsum-cong (λ i → Q.*-comm (A i j) (D j i))))

  fixed : (P A : Matrix r r) → (A ᵀ) · P ≋ A ᵀ → ip P A ≡ tr A
  fixed P A h = trans (cyclic P (A ᵀ)) (qsum-cong (λ i → h i i))

  fixed-product : (P : Matrix r r) (C : Matrix r s) (D : Matrix s r) →
    (C ᵀ) · P ≋ C ᵀ → ((C · D) ᵀ) · P ≋ (C · D) ᵀ
  fixed-product P C D h i j = trans
    (·-cong {B = P} {B′ = P} (ᵀ-· C D) (λ _ _ → refl) i j)
    (trans (·-assoc (D ᵀ) (C ᵀ) P i j)
      (trans (·-cong {A = D ᵀ} {A′ = D ᵀ} (λ _ _ → refl) h i j) (sym (ᵀ-· C D i j))))

  gram-nz : {B : Matrix r r} → Rank B s → (C : Matrix r s) (D : Matrix s r) →
    C · D ≋ B → det (gram C) ≢ 0ℚ
  gram-nz {B = B} rk C D eq with Rank.witness rk
  ... | i , j , nz = ℚ-gram.gram-det-nonzero C (tabulate i) λ z →
    nz (trans (det-cong (λ a b → sym (eq (i a) (j b))))
      (trans (det-mul (λ a b → C (i a) b) (λ a b → D a (j b)))
        (trans (cong (_* det (λ a b → D a (j b)))
          (trans (det-cong (λ a b → cong (λ x → C x b) (sym (lookup∘tabulate i a)))) z))
          (Q.*-zeroˡ (det (λ a b → D a (j b)))))))

  open import Matrix.Ring (CommutativeRing.ring Q.+-*-commutativeRing) using (sum-neg)

  projection : (C : Matrix r s) (N : Matrix s s) → gram C · N ≋ I →
    ∃ λ (P : Matrix r r) → (frob P ≡ ν s) ×
      (∀ (D : Matrix s r) → ip P (C · D) ≡ tr (C · D))
  projection {r} {s} C N inv = P , trans (inner D₀) trace , inner
    where
    D₀ : Matrix s r
    D₀ = N · (C ᵀ)
    P : Matrix r r
    P = C · D₀

    apply : (C ᵀ) · P ≋ C ᵀ
    apply i j = trans (sym (·-assoc (C ᵀ) C D₀ i j))
      (trans (sym (·-assoc (gram C) N (C ᵀ) i j))
        (trans (·-cong {B = C ᵀ} {B′ = C ᵀ} inv (λ _ _ → refl) i j)
          (·-identityˡ (C ᵀ) i j)))

    inner : ∀ D → ip P (C · D) ≡ tr (C · D)
    inner D = fixed P (C · D) (fixed-product P C D apply)

    trace : tr P ≡ ν s
    trace = trans (cyclic C D₀) (trans
      (qsum-cong (λ i → ·-assoc N (C ᵀ) C i i))
      (trans (cyclic N (gram C)) (trans (qsum-cong (λ i → inv i i)) (trace-I s))))

  estimate : (P A : Matrix r r) → frob P ≡ ν s → ip P A ≡ tr A →
    ν r ≤ ν s + frob (λ i j → I i j + A i j)
  estimate {r} {s} P A norm inner = Q.≤-trans (Q.≤-reflexive (sym (Q.+-identityʳ (ν r))))
    (Q.≤-trans (Q.+-monoʳ-≤ (ν r) nn) (Q.≤-reflexive equality))
    where
    nn : 0ℚ ≤ frob (λ i j → P i j + A i j)
    nn = qsum2-nonneg _ (λ i j → square-nonneg (P i j + A i j))

    expand : (X : Matrix r r) (v : ℚ) → frob X ≡ v → ip X A ≡ tr A →
      frob (λ i j → X i j + A i j) ≡ v + (frob A + (tr A + tr A))
    expand X v n e = trans (frob-add X A) (trans
      (cong₂ _+_ (cong (_+ frob A) n) (cong₂ _+_ e e))
      (Q.+-assoc v (frob A) (tr A + tr A)))

    unit : ∀ (X : Matrix r r) → ip I X ≡ tr X
    unit X = fixed I X (·-identityʳ (X ᵀ))

    equality : ν r + frob (λ i j → P i j + A i j) ≡ ν s + frob (λ i j → I i j + A i j)
    equality = trans (cong (ν r +_) (expand P (ν s) norm inner))
      (trans (sym (Q.+-assoc (ν r) (ν s) t))
      (trans (cong (_+ t) (Q.+-comm (ν r) (ν s)))
      (trans (Q.+-assoc (ν s) (ν r) t)
        (cong (ν s +_) (sym (expand I (ν r) (trans (unit I) (trace-I r)) (unit A)))))))
      where t = frob A + (tr A + tr A)

  from-factors : {B : Matrix r r} (C : Matrix r s) (D : Matrix s r) →
    C · D ≋ B → (P : Matrix r r) → frob P ≡ ν s →
    (∀ (E : Matrix s r) → ip P (C · E) ≡ tr (C · E)) →
    ν r ≤ ν s + frob (λ i j → I i j - B i j)
  from-factors {r} {s} {B} C D eq P norm inner = Q.≤-trans
    (estimate {s = s} P (C · E) norm (inner E))
    (Q.≤-reflexive (cong (ν s +_) change))
    where
    E : Matrix s r
    E i j = - D i j
    neg : ∀ i j → (C · E) i j ≡ - B i j
    neg i j = trans (qsum-cong (λ k → sym (Q.neg-distribʳ-* (C i k) (D k j))))
      (trans (sum-neg (λ k → C i k * D k j)) (cong -_ (eq i j)))
    change : frob (λ i j → I i j + (C · E) i j) ≡ frob (λ i j → I i j - B i j)
    change = qsum2-cong (λ i j → cong (λ x → (I i j + x) * (I i j + x)) (neg i j))

kernel-retention : ∀ {r s} {B : Matrix r r} → Rank B s → ν r ≤ ν s + frob (λ i j → I i j - B i j)
kernel-retention {B = B} rk =
  let C , D , eq = factor rk
      N , inv = right-inverse (gram C) (gram-nz {B = B} rk C D eq)
      P , norm , inner = projection C N inv
  in from-factors {B = B} C D eq P norm inner
