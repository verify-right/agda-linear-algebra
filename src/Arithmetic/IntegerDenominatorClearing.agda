{-# OPTIONS --safe --without-K #-}
-- BC-6 (denominator clearing): a rational solution of an integer linear system is an integer solution over a
-- common denominator.
--
-- Let A be an integer m × n matrix and x : Fin n → ℚᵘ with A x = 0 in ℚᵘ (unnormalised rationals, equality ≃).
-- With D = ∏ ↧ xᵢ the product of the denominators, each D / ↧ xᵢ is a natural number, so
-- vᵢ = ↥ xᵢ · (D / ↧ xᵢ) ∈ ℤ satisfies xᵢ ≃ vᵢ / D.  Then ι(A v) = D · (A x) = 0 in ℚᵘ, hence A v = 0 in ℤ.
module Arithmetic.IntegerDenominatorClearing where

open import Data.Nat.Base as ℕ using (ℕ; NonZero)
import Data.Nat.Properties as NP
open import Data.Nat.Divisibility using (_∣_; divides; m∣m*n; ∣n⇒∣m*n)
open import Data.Integer.Solver using (module +-*-Solver)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Rational.Unnormalised.Base using (ℚᵘ; mkℚᵘ; _≃_; *≡*; _/_; ↥_; ↧_; ↧ₙ_; 0ℚᵘ; _+_; _*_)
import Data.Rational.Unnormalised.Properties as QP
open import Data.Product.Base using (Σ; ∃; _,_; _×_; proj₁; proj₂)
open import Function.Base using (_$_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing)
import Matrix.Base as MB
module ZM = MB (CommutativeRing.semiring ZP.+-*-commutativeRing)
module QM = MB (CommutativeRing.semiring QP.+-*-commutativeRing)

-- Embedding ℤ ⊂ ℚᵘ.
ι : ℤ → ℚᵘ
ι z = mkℚᵘ z 0

-- Finite products of naturals and divisibility by a factor.
prod : ∀ {n} → (Fin n → ℕ) → ℕ
prod {ℕ.zero} f = 1
prod {ℕ.suc n} f = f zero ℕ.* prod (λ i → f (suc i))

factor-∣-prod : ∀ {n} (f : Fin n → ℕ) i → f i ∣ prod f
factor-∣-prod f zero = m∣m*n (prod (λ i → f (suc i)))
factor-∣-prod f (suc i) = ∣n⇒∣m*n (f zero) (factor-∣-prod (λ j → f (suc j)) i)

prod-pos : ∀ {n} (f : Fin n → ℕ) → (∀ i → NonZero (f i)) → NonZero (prod f)
prod-pos {ℕ.zero} f p = _
prod-pos {ℕ.suc n} f p = NP.m*n≢0 (f zero) (prod (λ i → f (suc i))) {{p zero}} {{prod-pos (λ i → f (suc i)) (λ i → p (suc i))}}

ι-+ : ∀ a b → ι (a ℤ.+ b) ≃ ι a + ι b
ι-+ a b = *≡* (trans (ZP.*-identityʳ (a ℤ.+ b))
  (sym (trans (ZP.*-identityʳ _) (cong₂ ℤ._+_ (ZP.*-identityʳ a) (ZP.*-identityʳ b)))))

ι-* : ∀ a b → ι (a ℤ.* b) ≃ ι a * ι b
ι-* a b = *≡* refl

sum-ι : ∀ {n} (f : Fin n → ℤ) → ι (ZM.sum f) ≃ QM.sum (λ i → ι (f i))
sum-ι {ℕ.zero} f = *≡* refl
sum-ι {ℕ.suc n} f = QP.≃-trans (ι-+ (f zero) (ZM.sum (λ i → f (suc i)))) (QP.+-cong (QP.≃-refl {ι (f zero)}) (sum-ι (λ i → f (suc i))))

-- One coordinate: if D = ↧ₙ xᵢ · e and v = ↥ xᵢ · e, then ι v ≃ ι D · xᵢ.
coordinate : ∀ (a : ℤ) (k e : ℕ) → ι (a ℤ.* + e) ≃ ι (+ (ℕ.suc k ℕ.* e)) * mkℚᵘ a k
coordinate a k e = *≡* (trans (cong (λ t → (a ℤ.* + e) ℤ.* + t) (NP.*-identityˡ (ℕ.suc k)))
  (trans (solve 3 (λ a b c → (a :* c) :* b := ((b :* c) :* a) :* con (+ 1)) refl a (+ ℕ.suc k) (+ e))
         (cong (λ t → (t ℤ.* a) ℤ.* + 1) (sym (ZP.pos-* (ℕ.suc k) e)))))
  where open import Data.Integer.Solver using (module +-*-Solver)
        open +-*-Solver

coordinate′ : ∀ (a : ℤ) (k e D : ℕ) → D ≡ ℕ.suc k ℕ.* e → ι (a ℤ.* + e) ≃ ι (+ D) * mkℚᵘ a k
coordinate′ a k e D eq = subst (λ t → ι (a ℤ.* + e) ≃ ι (+ t) * mkℚᵘ a k) (sym eq) (coordinate a k e)

eta : ∀ q → q ≡ mkℚᵘ (↥ q) (ℚᵘ.denominator-1 q)
eta (mkℚᵘ _ _) = refl

-- The same coordinate over the denominator suc d = ↧ₙ xᵢ · e.
coordinate-eq : ∀ (a : ℤ) (k e d : ℕ) → ℕ.suc d ≡ ℕ.suc k ℕ.* e → mkℚᵘ a k ≃ mkℚᵘ (a ℤ.* + e) d
coordinate-eq a k e d eq = *≡* (trans (cong (λ t → a ℤ.* + t) eq)
  (trans (cong (a ℤ.*_) (ZP.pos-* (ℕ.suc k) e)) (solve 3 (λ a b c → a :* (b :* c) := (a :* c) :* b) refl a (+ ℕ.suc k) (+ e))))
  where open +-*-Solver

div-data : ∀ m D → m ∣ D → ∃ λ e → D ≡ m ℕ.* e
div-data m D (divides q eq) = q , trans eq (NP.*-comm q m)

pos-pred : ∀ D → NonZero D → ∃ λ d → D ≡ ℕ.suc d
pos-pred (ℕ.suc d) _ = d , refl

-- Soundness of the scaled integer vector.
clear-denominators : ∀ {m n} (A : ZM.Matrix m n) (x : Fin n → ℚᵘ) →
  (∀ j → QM.sum (λ l → ι (A j l) * x l) ≃ 0ℚᵘ) →
  ∃ λ (d : ℕ) → ∃ λ (v : Fin n → ℤ) →
    (∀ i → x i ≃ v i / ℕ.suc d) × (∀ j → ZM.sum (λ l → A j l ℤ.* v l) ≡ + 0)
clear-denominators {m} {n} A x Ax = d , v , cx , zero-sum
  where
  den : Fin n → ℕ
  den i = ↧ₙ x i
  D : ℕ
  D = prod den
  nz : NonZero D
  nz = prod-pos den (λ i → _)
  d : ℕ
  d = proj₁ (pos-pred D nz)
  Dd : D ≡ ℕ.suc d
  Dd = proj₂ (pos-pred D nz)
  dv : ∀ i → ∃ λ e → D ≡ den i ℕ.* e
  dv i = div-data (den i) D (factor-∣-prod den i)
  v : Fin n → ℤ
  v i = ↥ x i ℤ.* + proj₁ (dv i)
  cx : ∀ i → x i ≃ v i / ℕ.suc d
  cx i = QP.≃-trans (QP.≃-reflexive (eta (x i))) $ coordinate-eq (↥ x i) (ℚᵘ.denominator-1 (x i)) (proj₁ (dv i)) d (trans (sym Dd) (proj₂ (dv i)))
  vD : ∀ i → ι (v i) ≃ ι (+ D) * x i
  vD i = QP.≃-trans (coordinate′ (↥ x i) (ℚᵘ.denominator-1 (x i)) (proj₁ (dv i)) D (proj₂ (dv i)))
    (QP.*-cong (QP.≃-refl {ι (+ D)}) (QP.≃-sym (QP.≃-reflexive (eta (x i)))))
  zero-sum : ∀ j → ZM.sum (λ l → A j l ℤ.* v l) ≡ + 0
  term : ∀ j l → ι (A j l ℤ.* v l) ≃ ι (+ D) * (ι (A j l) * x l)
  term j l = QP.≃-trans (ι-* (A j l) (v l))
    (QP.≃-trans (QP.*-cong (QP.≃-refl {ι (A j l)}) (vD l))
      (QP.≃-trans (QP.≃-sym (QP.*-assoc (ι (A j l)) (ι (+ D)) (x l)))
        (QP.≃-trans (QP.*-cong (QP.*-comm (ι (A j l)) (ι (+ D))) (QP.≃-refl {x l}))
          (QP.*-assoc (ι (+ D)) (ι (A j l)) (x l)))))
  scaled : ∀ j → ι (ZM.sum (λ l → A j l ℤ.* v l)) ≃ 0ℚᵘ
  scaled j = QP.≃-trans (sum-ι (λ l → A j l ℤ.* v l))
    (QP.≃-trans (QM.sum-cong-≋ {n} (term j))
      (QP.≃-trans (QP.≃-sym (QM.*-distribˡ-sum {n} (ι (+ D)) (λ l → ι (A j l) * x l)))
        (QP.≃-trans (QP.*-cong (QP.≃-refl {ι (+ D)}) (Ax j)) (QP.*-zeroʳ (ι (+ D))))))
  zero-sum j = QP.p≃0⇒↥p≡0 (ι (ZM.sum (λ l → A j l ℤ.* v l))) (scaled j)
