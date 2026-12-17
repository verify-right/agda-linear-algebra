{-# OPTIONS --safe --without-K #-}
-- Counts of full-rank matrices and of invertible matrices over 𝔽_q.
--
-- From `RankCountClosed.closed` (N · F(R,R) = F(m,R) · F(n,R)) and F(R,R) ≠ 0:
--   • m × n matrices of rank n (full column rank):   N m n n = ∏_{i<n} (q^m − q^i)     (`full-column`),
--   • m × n matrices of rank m (full row rank):      N m n m = ∏_{i<m} (q^n − q^i)     (`full-row`),
--   • invertible n × n matrices (rank n):            |GLₙ| = ∏_{i<n} (q^n − q^i)       (`gl-count`),
-- stated over ℤ, the products being those of `F`. A square matrix is invertible exactly when it has rank n.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankCountFull {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _*_; _-_; _^_)
import Data.Integer.Properties as ZP
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.RankCount isField inverse nontrivial using (N)
open import LinearAlgebra.RankCountClosed isField inverse nontrivial using (F; qz; closed; pos-^)

private
  two≤ : ∀ {k} (a b : Fin k) → a ≢ b → 2 ℕ.≤ k
  two≤ {zero} () b ne
  two≤ {suc zero} Fin.zero Fin.zero ne = ⊥-elim (ne refl)
  two≤ {suc (suc k)} a b ne = s≤s (s≤s z≤n)

  1<q : 1 ℕ.< q
  1<q = two≤ 𝟙 𝟘 nontrivial

  -- q^R < q^m for R < m.
  pow-< : ∀ R m → R ℕ.< m → q ℕ.^ R ℕ.< q ℕ.^ m
  pow-< R m lt = NP.^-monoʳ-< q 1<q lt

  pred-ex : ∀ d → 0 ℕ.< d → ∃ λ e → d ≡ suc e
  pred-ex (suc e) _ = e , refl

  -- q^m − q^R = + suc e for R < m.
  diff-succ : ∀ R m → R ℕ.< m → ∃ λ e → qz ^ m - qz ^ R ≡ + suc e
  diff-succ R m lt with pred-ex (q ℕ.^ m ℕ.∸ q ℕ.^ R) (NP.m<n⇒0<n∸m (pow-< R m lt))
  ... | e , eq = e , trans (cong₂ _-_ (sym (pos-^ m)) (sym (pos-^ R)))
    (trans (trans (ZP.m-n≡m⊖n (q ℕ.^ m) (q ℕ.^ R)) (ZP.⊖-≥ (NP.<⇒≤ (pow-< R m lt)))) (cong +_ eq))

  -- F m R is a successor when R ≤ m: every factor q^m − q^i with i < m is positive.
  F-succ : ∀ R m → R ℕ.≤ m → ∃ λ k → F m R ≡ + suc k
  F-succ zero m le = 0 , refl
  F-succ (suc R) m le with F-succ R m (NP.≤-trans (NP.n≤1+n R) le) | diff-succ R m le
  ... | k , eq | e , eq′ = _ , trans (cong₂ _*_ eq eq′) refl

  cancel : ∀ {k} (a b : ℤ) → a * + suc k ≡ b * + suc k → a ≡ b
  cancel {k} a b = ZP.*-cancelʳ-≡ a b (+ suc k)

-- Full column rank: m × n matrices of rank n.
full-column : ∀ m n → + (N m n n) ≡ F m n
full-column m n with F-succ n n NP.≤-refl
... | k , eq = cancel (+ (N m n n)) (F m n)
  (trans (cong (+ (N m n n) *_) (sym eq)) (trans (closed m n n) (cong (F m n *_) eq)))

-- Full row rank: m × n matrices of rank m.
full-row : ∀ m n → + (N m n m) ≡ F n m
full-row m n with F-succ m m NP.≤-refl
... | k , eq = cancel (+ (N m n m)) (F n m)
  (trans (cong (+ (N m n m) *_) (sym eq)) (trans (closed m n m) (trans (cong (_* F n m) eq) (ZP.*-comm (+ suc k) (F n m)))))

-- Invertible n × n matrices (rank n): |GLₙ| = ∏_{i<n} (qⁿ − qⁱ).
gl-count : ∀ n → + (N n n n) ≡ F n n
gl-count n = full-column n n
