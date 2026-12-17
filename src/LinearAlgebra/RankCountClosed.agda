{-# OPTIONS --safe --without-K #-}
-- The number of matrices of a given rank over 𝔽_q, in closed form.
--
-- With F(m, R) = ∏_{i<R} (q^m − q^i) (over ℤ), the number N m n R of lists of m rows in 𝔽_qⁿ of rank R satisfies
--   N m n R · F(R, R) = F(m, R) · F(n, R)                                             (`closed`),
-- i.e. N = ∏_{i<R} (q^m − q^i)(q^n − q^i) / (q^R − q^i), the classical count of m × n matrices of rank R
-- (Landsberg's E^{A,B,R}(q) in the Bravyi–Hastings report; e.g. R. Lidl, H. Niederreiter, Finite Fields; exact
-- source citation still to be added). Proof: induction on m with `RankCount.recursion`, using
-- F(m+1, R+1) = (q^{m+1} − 1) q^R F(m, R) (`F-shift`) and the identity q (q^m − q^R) + (q^{R+1} − 1) = q^{m+1} − 1.
-- Checked numerically in experiments/qec/rank_count_check.py.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankCountClosed {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_; -_; _^_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Relation.Nullary using (yes; no)
import Relation.Binary.PropositionalEquality
open import LinearAlgebra.RankCount isField inverse nontrivial using (N; recursion; N-empty; N-big; N-zero)

qz : ℤ
qz = + q

F : ℕ → ℕ → ℤ
F m zero = + 1
F m (suc R) = F m R * (qz ^ m - qz ^ R)

-- + (q ^ k) = qz ^ k.
pos-^ : ∀ k → + (q ℕ.^ k) ≡ qz ^ k
pos-^ zero = refl
pos-^ (suc k) = trans (ZP.pos-* q (q ℕ.^ k)) (cong (qz *_) (pos-^ k))

-- F(m+1, R+1) = (q^{m+1} − 1) q^R F(m, R).
F-shift : ∀ m R → F (suc m) (suc R) ≡ (qz ^ suc m - + 1) * qz ^ R * F m R
F-shift m zero = base (qz ^ suc m)
  where
  base : ∀ a → + 1 * (a - + 1) ≡ (a - + 1) * + 1 * + 1
  base = solve-∀
F-shift m (suc R) = trans (cong (_* (qz ^ suc m - qz ^ suc R)) (F-shift m R)) (lemma qz (qz ^ m) (qz ^ R) (F m R))
  where
  lemma : ∀ c a y f → (c * a - + 1) * y * f * (c * a - c * y) ≡ (c * a - + 1) * (c * y) * (f * (a - y))
  lemma = solve-∀

-- F(n, R+1) = 0 for n ≤ R (the factor q^n − q^n occurs).
F-vanish : ∀ n R → n ℕ.≤ R → F n (suc R) ≡ + 0
F-vanish .zero zero ℕ.z≤n = refl
F-vanish n (suc R) le with n NP.≟ suc R
... | yes refl = trans (cong (F (suc R) (suc R) *_) (ZP.+-inverseʳ (qz ^ suc R))) (ZP.*-zeroʳ (F (suc R) (suc R)))
... | no ne = trans (cong (_* (qz ^ n - qz ^ suc R)) (F-vanish n R (NP.≤-pred (NP.≤∧≢⇒< le ne)))) (ZP.*-zeroˡ (qz ^ n - qz ^ suc R))

private
  N-one : ∀ m n → N m n 0 ≡ 1
  N-one zero n = N-empty n 0
  N-one (suc m) n = trans (N-zero m n) (N-one m n)

  q-nonzero : ℕ.NonZero q
  q-nonzero = ℕ.>-nonZero (NP.≤-trans (ℕ.s≤s ℕ.z≤n) (Data.Fin.Properties.toℕ<n 𝟘))
    where import Data.Fin.Properties

  -- + (a ∸ b) = + a − + b for b ≤ a.
  pos-∸ : ∀ a b → b ℕ.≤ a → + (a ℕ.∸ b) ≡ + a - + b
  pos-∸ a b le = sym (trans (ZP.m-n≡m⊖n a b) (ZP.⊖-≥ le))

closed : ∀ m n R → + (N m n R) * F R R ≡ F m R * F n R
closed m n zero = cong (λ k → + k * + 1) (N-one m n)
closed zero n (suc R) = trans (cong (λ k → + k * F (suc R) (suc R)) (N-empty n (suc R)))
  (trans (ZP.*-zeroˡ (F (suc R) (suc R))) (sym (trans (cong (_* F n (suc R)) (F-vanish 0 R ℕ.z≤n)) (ZP.*-zeroˡ (F n (suc R))))))
closed (suc m) n (suc R) with suc R NP.≤? n
... | no nle = trans (cong (λ k → + k * F (suc R) (suc R)) (N-big (suc m) n (suc R) (NP.≰⇒> nle)))
    (trans (ZP.*-zeroˡ (F (suc R) (suc R))) (sym (trans (cong (F (suc m) (suc R) *_) (F-vanish n R (NP.≤-pred (NP.≰⇒> nle)))) (ZP.*-zeroʳ (F (suc m) (suc R))))))
... | yes le = begin
    + (N (suc m) n (suc R)) * D1
      ≡⟨ cong (_* D1) (trans (cong +_ (recursion m n R)) N-in-ℤ) ⟩
    (c * y * N1 + (b - y) * N0) * D1
      ≡⟨ step₁ c y b N1 N0 D1 ⟩
    c * y * (N1 * D1) + (b - y) * (N0 * D1)
      ≡⟨ cong₂ (λ u v → c * y * u + (b - y) * v) (closed m n (suc R)) (trans (cong (N0 *_) (F-shift R R)) (step₂ N0 c y D0)) ⟩
    c * y * (F m (suc R) * F n (suc R)) + (b - y) * ((c * y - + 1) * y * (N0 * D0))
      ≡⟨ cong (λ w → c * y * (F m (suc R) * F n (suc R)) + (b - y) * ((c * y - + 1) * y * w)) (closed m n R) ⟩
    c * y * ((F m R * (a - y)) * (F n R * (b - y))) + (b - y) * ((c * y - + 1) * y * (F m R * F n R))
      ≡⟨ step₃ c a y b (F m R) (F n R) ⟩
    ((c * a - + 1) * y * F m R) * (F n R * (b - y))
      ≡⟨ cong (_* F n (suc R)) (sym (F-shift m R)) ⟩
    F (suc m) (suc R) * F n (suc R) ∎
  where
  open Relation.Binary.PropositionalEquality.≡-Reasoning
  c = qz
  a = qz ^ m
  y = qz ^ R
  b = qz ^ n
  N1 = + (N m n (suc R))
  N0 = + (N m n R)
  D1 = F (suc R) (suc R)
  D0 = F R R
  instance _ = q-nonzero
  qR≤qn : q ℕ.^ R ℕ.≤ q ℕ.^ n
  qR≤qn = NP.^-monoʳ-≤ q (NP.≤-trans (NP.n≤1+n R) le)
  N-in-ℤ : + (q ℕ.^ suc R ℕ.* N m n (suc R) ℕ.+ (q ℕ.^ n ℕ.∸ q ℕ.^ R) ℕ.* N m n R) ≡ c * y * N1 + (b - y) * N0
  N-in-ℤ = trans (ZP.pos-+ (q ℕ.^ suc R ℕ.* N m n (suc R)) ((q ℕ.^ n ℕ.∸ q ℕ.^ R) ℕ.* N m n R)) (cong₂ _+_
    (trans (ZP.pos-* (q ℕ.^ suc R) (N m n (suc R))) (cong (_* N1) (pos-^ (suc R))))
    (trans (ZP.pos-* (q ℕ.^ n ℕ.∸ q ℕ.^ R) (N m n R)) (cong (_* N0) (trans (pos-∸ (q ℕ.^ n) (q ℕ.^ R) qR≤qn) (cong₂ _-_ (pos-^ n) (pos-^ R))))))
  step₁ : ∀ c y b N1 N0 D1 → (c * y * N1 + (b - y) * N0) * D1 ≡ c * y * (N1 * D1) + (b - y) * (N0 * D1)
  step₁ = solve-∀
  step₂ : ∀ N0 c y D0 → N0 * ((c * y - + 1) * y * D0) ≡ (c * y - + 1) * y * (N0 * D0)
  step₂ = solve-∀
  step₃ : ∀ c a y b fm fn → c * y * ((fm * (a - y)) * (fn * (b - y))) + (b - y) * ((c * y - + 1) * y * (fm * fn))
            ≡ ((c * a - + 1) * y * fm) * (fn * (b - y))
  step₃ = solve-∀
