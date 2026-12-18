{-# OPTIONS --safe --without-K #-}
-- Division with a balanced remainder: for t ∈ ℤ and m > 0 there is q ∈ ℤ
-- with 2·|t − q·m| ≤ m (`balanced`). The remainder r = t mod m ∈ [0, m) is
-- kept when 2r ≤ m; otherwise q + 1 is used and the remainder is r − m,
-- of absolute value m − r < m/2. `balanced-signed` handles a nonzero
-- divisor n of either sign.
module Integer.BalancedDivision where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Nat.Tactic.RingSolver as NS using ()
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; ∣_∣; _-_; _+_; _*_; -_)
import Data.Integer.Properties as ZP
open import Data.Integer.DivMod using (a≡a%ℕn+[a/ℕn]*n; n%ℕd<d)
open import Data.Integer.Tactic.RingSolver as ZS using ()
open import Data.Product.Base using (Σ; _,_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; cong; sym; trans)

private
  sub-add : ∀ a b → (a + b) - b ≡ a
  sub-add = ZS.solve-∀
  shift : ∀ a x m → (a + x * m) - (x + + 1) * m ≡ a - m
  shift = ZS.solve-∀
  double : ∀ k → 2 ℕ.* k ≡ k ℕ.+ k
  double = NS.solve-∀
  neg-shift : ∀ a x m → a - (x * m) ≡ a - (x * m)
  neg-shift a x m = refl

balanced : ∀ (t : ℤ) (m : ℕ) .{{_ : ℕ.NonZero m}} → Σ ℤ λ q → 2 ℕ.* ∣ t - q * + m ∣ ℕ.≤ m
balanced t m = go (t ℤ.%ℕ m) (t ℤ./ℕ m) (a≡a%ℕn+[a/ℕn]*n t m) (n%ℕd<d′ t m) (2 ℕ.* (t ℤ.%ℕ m) NP.≤? m)
  where
  open import Data.Integer.DivMod using (n%ℕd<d)
  n%ℕd<d′ : ∀ t m .{{_ : ℕ.NonZero m}} → t ℤ.%ℕ m ℕ.< m
  n%ℕd<d′ = n%ℕd<d
  go : ∀ r q0 → t ≡ + r + q0 * + m → r ℕ.< m → Relation.Nullary.Dec (2 ℕ.* r ℕ.≤ m) → Σ ℤ λ q → 2 ℕ.* ∣ t - q * + m ∣ ℕ.≤ m
  go r q0 eq r<m (yes h) = q0 , P.subst (λ z → 2 ℕ.* z ℕ.≤ m) (sym (cong ∣_∣ rho)) h
    where rho : t - q0 * + m ≡ + r
          rho = trans (cong (λ z → z - q0 * + m) eq) (sub-add (+ r) (q0 * + m))
  go r q0 eq r<m (no ¬h) = (q0 + + 1) , P.subst (λ z → 2 ℕ.* z ℕ.≤ m) (sym (cong ∣_∣ rho)) bound
    where
    m<2r : m ℕ.< 2 ℕ.* r
    m<2r = NP.≰⇒> ¬h
    k = m ℕ.∸ r
    r+k : r ℕ.+ k ≡ m
    r+k = NP.m+[n∸m]≡n (NP.<⇒≤ r<m)
    rho : t - (q0 + + 1) * + m ≡ - + k
    rho = trans (cong (λ z → z - (q0 + + 1) * + m) eq)
          (trans (shift (+ r) q0 (+ m))
            (trans (ZP.m-n≡m⊖n r m) (ZP.⊖-≰ (NP.<⇒≱ r<m))))
    -- k < r because r + k = m < 2r
    k<r : k ℕ.< r
    k<r = NP.+-cancelˡ-< r k r (P.subst₂ ℕ._<_ (sym r+k) (double r) m<2r)
    bound : 2 ℕ.* ∣ - + k ∣ ℕ.≤ m
    bound = P.subst (λ z → 2 ℕ.* z ℕ.≤ m) (sym (ZP.∣-i∣≡∣i∣ (+ k)))
      (P.subst (2 ℕ.* k ℕ.≤_) r+k (P.subst (ℕ._≤ r ℕ.+ k) (sym (double k)) (NP.+-mono-≤ (NP.<⇒≤ k<r) (NP.≤-refl {k}))))

private
  neg-neg-mul : ∀ q m → (- q) * (- m) ≡ q * m
  neg-neg-mul = ZS.solve-∀

balanced-signed : ∀ (t n : ℤ) → n P.≢ + 0 → Σ ℤ λ q → 2 ℕ.* ∣ t - q * n ∣ ℕ.≤ ∣ n ∣
balanced-signed t (+ zero) nz = Relation.Nullary.contradiction refl nz
  where open import Relation.Nullary using (contradiction)
balanced-signed t (+ suc m) _ = balanced t (suc m)
balanced-signed t -[1+ k ] _ with balanced t (suc k)
... | q , h = - q , P.subst (λ z → 2 ℕ.* ∣ t - z ∣ ℕ.≤ suc k) (sym (neg-neg-mul q (+ suc k))) h
