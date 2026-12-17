{-# OPTIONS --safe --without-K #-}
-- Nonnegativity of the two-flag table over a finite field 𝔽_q.
-- For decreasing flags F_i ⊇ F_{i+1}, G_j ⊇ G_{j+1} and R(i,j) = dim(F_i ∩ G_j),
--   w(i,j) = R(i,j) − R(i+1,j) − R(i,j+1) + R(i+1,j+1) ≥ 0.
-- Each step is given by kernels: F_i = ker P, F_{i+1} = ker [P;P′], G_j = ker Q, G_{j+1} = ker [Q;Q′],
-- so R is a nullity of a stacked matrix and `two-flag` is the subtraction-free form
--   ν[[P;P′];Q] + ν[P;[Q;Q′]] ≤ ν[P;Q] + ν[[P;P′];[Q;Q′]],
-- which is `RankSubmodular.submodular` at A = P′, C = Q′, B = [P;Q] after reordering rows.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FlagTable {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base using (_+_; _≤_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-comm)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (module Equivalence)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong₂; subst₂)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Kernel; module Solve)
open import LinearAlgebra.RankSubspace isField inverse nontrivial using (stackM; stack-kernel)
open import LinearAlgebra.RankSubmodular isField inverse nontrivial using (same-kernel; submodular)

private
  module E {a b n} (U : Matrix a n) (V : Matrix b n) (v : _) = Equivalence (stack-kernel U V v)
  split : ∀ {a b n} (U : Matrix a n) (V : Matrix b n) v → Kernel (stackM U V) v → _
  split U V v = E.to U V v
  join : ∀ {a b n} (U : Matrix a n) (V : Matrix b n) v → _ → Kernel (stackM U V) v
  join U V v = E.from U V v

two-flag : ∀ {p p′ s s′ n} (P : Matrix p n) (P′ : Matrix p′ n) (Q : Matrix s n) (Q′ : Matrix s′ n) →
  Solve.nullity (stackM (stackM P P′) Q) + Solve.nullity (stackM P (stackM Q Q′))
    ≤ Solve.nullity (stackM P Q) + Solve.nullity (stackM (stackM P P′) (stackM Q Q′))
two-flag P P′ Q Q′ = subst₂ _≤_ (cong₂ _+_ e₁ e₂) (trans (+-comm (Solve.nullity (stackM (stackM P′ Q′) (stackM P Q))) (Solve.nullity (stackM P Q))) (cong₂ _+_ refl e₃)) (submodular P′ Q′ (stackM P Q))
  where
  B = stackM P Q
  -- ν[P′;[P;Q]] = ν[[P;P′];Q]
  e₁ : Solve.nullity (stackM P′ B) ≡ Solve.nullity (stackM (stackM P P′) Q)
  e₁ = same-kernel _ _
    (λ v k → let (k′ , kb) = split P′ B v k ; (kp , kq) = split P Q v kb in join (stackM P P′) Q v (join P P′ v (kp , k′) , kq))
    (λ v k → let (kpp , kq) = split (stackM P P′) Q v k ; (kp , k′) = split P P′ v kpp in join P′ B v (k′ , join P Q v (kp , kq)))
  -- ν[Q′;[P;Q]] = ν[P;[Q;Q′]]
  e₂ : Solve.nullity (stackM Q′ B) ≡ Solve.nullity (stackM P (stackM Q Q′))
  e₂ = same-kernel _ _
    (λ v k → let (k′ , kb) = split Q′ B v k ; (kp , kq) = split P Q v kb in join P (stackM Q Q′) v (kp , join Q Q′ v (kq , k′)))
    (λ v k → let (kp , kqq) = split P (stackM Q Q′) v k ; (kq , k′) = split Q Q′ v kqq in join Q′ B v (k′ , join P Q v (kp , kq)))
  -- ν[[P′;Q′];[P;Q]] = ν[[P;P′];[Q;Q′]]
  e₃ : Solve.nullity (stackM (stackM P′ Q′) B) ≡ Solve.nullity (stackM (stackM P P′) (stackM Q Q′))
  e₃ = same-kernel _ _
    (λ v k → let (k₁ , kb) = split (stackM P′ Q′) B v k ; (k′ , kq′) = split P′ Q′ v k₁ ; (kp , kq) = split P Q v kb in
       join (stackM P P′) (stackM Q Q′) v (join P P′ v (kp , k′) , join Q Q′ v (kq , kq′)))
    (λ v k → let (kpp , kqq) = split (stackM P P′) (stackM Q Q′) v k ; (kp , k′) = split P P′ v kpp ; (kq , kq′) = split Q Q′ v kqq in
       join (stackM P′ Q′) B v (join P′ Q′ v (k′ , kq′) , join P Q v (kp , kq)))

-- Marginals by telescoping, for any table R : ℕ → ℕ → ℕ (subtraction-free):
--   ∑_{j<J} (R(i,j) + R(i+1,j+1)) + R(i+1,0) + R(i,J) = ∑_{j<J} (R(i+1,j) + R(i,j+1)) + R(i,0) + R(i+1,J),
-- i.e. ∑_{j<J} w(i,j) = (R(i,0) − R(i+1,0)) − (R(i,J) − R(i+1,J)).
open import Data.Nat.Base using (zero; suc)
open import Data.Nat.Properties using (+-assoc)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (cong)

Σ< : ℕ → (ℕ → ℕ) → ℕ
Σ< zero g = 0
Σ< (suc J) g = Σ< J g + g J

private
  shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  shuffle a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d))
    (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

  rearrange₁ : ∀ A B′ b₀ a → (A + B′) + (b₀ + a) ≡ (A + a) + (B′ + b₀)
  rearrange₁ = solve-∀
  rearrange₂ : ∀ A′ a₀ B b → (A′ + a₀) + (B + b) ≡ (B + A′) + (a₀ + b)
  rearrange₂ = solve-∀
  step-eq : ∀ S′ x y S z → S′ + y ≡ S + z → (S′ + x) + y ≡ (S + z) + x
  step-eq S′ x y S z e = trans (solve₁ S′ x y) (cong (_+ x) e)
    where
    solve₁ : ∀ S′ x y → (S′ + x) + y ≡ (S′ + y) + x
    solve₁ = solve-∀

-- One-variable telescope: ∑_{j<J} g(j+1) + g 0 = ∑_{j<J} g j + g J.
telescope : ∀ J (g : ℕ → ℕ) → Σ< J (λ j → g (suc j)) + g 0 ≡ Σ< J g + g J
telescope zero g = refl
telescope (suc J) g = step-eq (Σ< J (λ j → g (suc j))) (g (suc J)) (g 0) (Σ< J g) (g J) (telescope J g)

Σ<-+ : ∀ J (g h : ℕ → ℕ) → Σ< J (λ j → g j + h j) ≡ Σ< J g + Σ< J h
Σ<-+ zero g h = refl
Σ<-+ (suc J) g h = trans (cong (_+ (g J + h J)) (Σ<-+ J g h)) (shuffle (Σ< J g) (Σ< J h) (g J) (h J))

marginal : ∀ (R : ℕ → ℕ → ℕ) i J →
  Σ< J (λ j → R i j + R (suc i) (suc j)) + (R (suc i) 0 + R i J)
    ≡ Σ< J (λ j → R (suc i) j + R i (suc j)) + (R i 0 + R (suc i) J)
marginal R i J =
  trans (cong (_+ (R (suc i) 0 + R i J)) (Σ<-+ J (R i) (λ j → R (suc i) (suc j))))
  (trans (rearrange₁ (Σ< J (R i)) (Σ< J (λ j → R (suc i) (suc j))) (R (suc i) 0) (R i J))
  (trans (cong₂ _+_ (sym (telescope J (R i))) (telescope J (R (suc i))))
  (trans (rearrange₂ (Σ< J (λ j → R i (suc j))) (R i 0) (Σ< J (R (suc i))) (R (suc i) J))
  (cong (_+ (R i 0 + R (suc i) J)) (sym (Σ<-+ J (R (suc i)) (λ j → R i (suc j))))))))
