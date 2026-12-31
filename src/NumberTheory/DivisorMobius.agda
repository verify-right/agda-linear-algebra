{-# OPTIONS --safe --without-K #-}
-- Divisor sums Σ_{d ∣ n} f(d) over ℕ and their inversion.
--
-- `divisorSum n f` sums f(d) over the divisors 1 ≤ d ≤ n of n. The divisor
-- sum operator is invertible on sequences indexed by n ≥ 1: its matrix in
-- the basis of the divisor poset is unitriangular, because the divisor
-- n ∣ n contributes f(n) and every other divisor is smaller.
--   * `divisorSum-injective`: if Σ_{d∣n} a(d) = Σ_{d∣n} b(d) for all n ≥ 1,
--     then a(n) = b(n) for all n ≥ 1 (strong induction on n).
--   * `recover`: when N(n) = Σ_{d∣n} d·B(d), the counts B(n) are computed
--     from N alone by the recursion
--       B(n) = (N(n) ∸ Σ_{d∣n, d<n} d·B(d)) / n,
--     and `recover-correct` proves the computed values equal B.
-- This is Möbius inversion on the divisor lattice in its recursive form:
-- the recursion computes the inverse of the zeta matrix row by row. The
-- closed form n·B(n) = Σ_{d∣n} μ(n/d) N(d) is in `NumberTheory.DivisorMobiusClosed`.
-- Reference: G. H. Hardy and E. M. Wright, An Introduction to the Theory of
--   Numbers, 6th ed., 2008, Theorem 266 (Möbius inversion formula);
--   R. P. Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., 2012,
--   Proposition 3.7.1 (Möbius inversion on a locally finite poset).
module NumberTheory.DivisorMobius where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _/_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties as ℕP using (+-identityʳ; m+n∸m≡n; ≤-refl; ≤-trans; n≤1+n)
open import Data.Nat.DivMod using (m*n/n≡m)
open import Data.Nat.Divisibility using (_∣_; _∣?_; ∣-refl)
open import Relation.Nullary.Decidable.Core using (yes; no)
import Data.Sum.Base
open import Relation.Nullary.Negation using (contradiction; ¬_)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂)

------------------------------------------------------------------------
-- Sums over 1, …, n

Σ≤ : ℕ → (ℕ → ℕ) → ℕ
Σ≤ zero    g = 0
Σ≤ (suc k) g = Σ≤ k g + g (suc k)

Σ≤-cong : ∀ k {g h : ℕ → ℕ} → (∀ d → 1 ≤ d → d ≤ k → g d ≡ h d) → Σ≤ k g ≡ Σ≤ k h
Σ≤-cong zero    eq = refl
Σ≤-cong (suc k) eq =
  cong₂ _+_ (Σ≤-cong k λ d 1≤d d≤k → eq d 1≤d (ℕP.m≤n⇒m≤1+n d≤k)) (eq (suc k) (s≤s z≤n) ≤-refl)

Σ≤-zero : ∀ k {g : ℕ → ℕ} → (∀ d → 1 ≤ d → d ≤ k → g d ≡ 0) → Σ≤ k g ≡ 0
Σ≤-zero k eq = trans (Σ≤-cong k eq) (zeros k)
  where
  zeros : ∀ k → Σ≤ k (λ _ → 0) ≡ 0
  zeros zero    = refl
  zeros (suc k) = trans (+-identityʳ _) (zeros k)

-- A sum with a single nonzero term c.
Σ≤-point : ∀ k c {g : ℕ → ℕ} → 1 ≤ c → c ≤ k → (∀ d → d ≢ c → g d ≡ 0) → Σ≤ k g ≡ g c
Σ≤-point zero    c 1≤c c≤0 _ = contradiction (≤-trans 1≤c c≤0) λ ()
Σ≤-point (suc k) c {g} 1≤c c≤ eq with c ℕP.≟ suc k
... | yes refl = trans (cong (_+ g (suc k)) (Σ≤-zero k λ d _ d≤k →
        eq d λ d≡ → ℕP.<-irrefl refl (s≤s (≤-trans (ℕP.≤-reflexive (sym d≡)) d≤k))))
      refl
... | no c≢ = trans (cong₂ _+_ (Σ≤-point k c 1≤c (ℕP.≤-pred (ℕP.≤∧≢⇒< c≤ c≢)) eq)
                                (eq (suc k) λ e → c≢ (sym e)))
                    (+-identityʳ (g c))

------------------------------------------------------------------------
-- Divisor sums

-- f restricted to the divisors of n, as a function on ℕ.
restrict : ℕ → (ℕ → ℕ) → ℕ → ℕ
restrict n f d with d ∣? n
... | yes _ = f d
... | no  _ = 0

divisorSum : ℕ → (ℕ → ℕ) → ℕ
divisorSum n f = Σ≤ n (restrict n f)

-- The divisors of n other than n itself.
properSum : ℕ → (ℕ → ℕ) → ℕ
properSum zero    f = 0
properSum (suc k) f = Σ≤ k (restrict (suc k) f)

restrict-yes : ∀ n f {d} → d ∣ n → restrict n f d ≡ f d
restrict-yes n f {d} d∣n with d ∣? n
... | yes _ = refl
... | no ¬d = contradiction d∣n ¬d

restrict-no : ∀ n f {d} → ¬ d ∣ n → restrict n f d ≡ 0
restrict-no n f {d} ¬d∣n with d ∣? n
... | yes d = contradiction d ¬d∣n
... | no  _ = refl

restrict-self : ∀ n f → restrict n f n ≡ f n
restrict-self n f with n ∣? n
... | yes _ = refl
... | no ¬n = contradiction ∣-refl ¬n

divisorSum-suc : ∀ k f → divisorSum (suc k) f ≡ properSum (suc k) f + f (suc k)
divisorSum-suc k f = cong (Σ≤ k (restrict (suc k) f) +_) (restrict-self (suc k) f)

restrict-cong : ∀ n {f g : ℕ → ℕ} d → f d ≡ g d → restrict n f d ≡ restrict n g d
restrict-cong n d eq with d ∣? n
... | yes _ = eq
... | no  _ = refl

-- The proper divisor sum depends only on values below n.
properSum-cong : ∀ k {f g : ℕ → ℕ} → (∀ d → 1 ≤ d → d ≤ k → f d ≡ g d) →
                 properSum (suc k) f ≡ properSum (suc k) g
properSum-cong k eq = Σ≤-cong k λ d 1≤d d≤k → restrict-cong (suc k) d (eq d 1≤d d≤k)

------------------------------------------------------------------------
-- Inversion: uniqueness

private
  +-cancelˡ : ∀ a {b c} → a + b ≡ a + c → b ≡ c
  +-cancelˡ a = ℕP.+-cancelˡ-≡ a _ _

  injective-below : ∀ {a b : ℕ → ℕ} → (∀ n → 1 ≤ n → divisorSum n a ≡ divisorSum n b) →
                    ∀ B n → 1 ≤ n → n ≤ B → a n ≡ b n
  injective-below eq zero    n 1≤n n≤0 = contradiction (≤-trans 1≤n n≤0) λ ()
  injective-below {a} {b} eq (suc B) (suc k) _ n≤ with ℕP.m≤n⇒m<n∨m≡n n≤
  ... | Data.Sum.Base.inj₁ (s≤s n≤B) = injective-below eq B (suc k) (s≤s z≤n) n≤B
  ... | Data.Sum.Base.inj₂ refl =
    let below : ∀ d → 1 ≤ d → d ≤ k → a d ≡ b d
        below d 1≤d d≤k = injective-below eq B d 1≤d d≤k
        p = properSum-cong k below
    in +-cancelˡ (properSum (suc k) b)
         (trans (cong (_+ a (suc k)) (sym p))
         (trans (sym (divisorSum-suc k a))
         (trans (eq (suc k) (s≤s z≤n)) (divisorSum-suc k b))))

divisorSum-injective : ∀ {a b : ℕ → ℕ} → (∀ n → 1 ≤ n → divisorSum n a ≡ divisorSum n b) →
                       ∀ n → 1 ≤ n → a n ≡ b n
divisorSum-injective eq n 1≤n = injective-below eq n n 1≤n ≤-refl

------------------------------------------------------------------------
-- Inversion: recovering B from N(n) = Σ_{d∣n} d·B(d)

-- `table N k d` is the recovered value at d, computed from N(1), …, N(k).
table : (ℕ → ℕ) → ℕ → ℕ → ℕ
table N zero    d = 0
table N (suc k) d with d ℕP.≟ suc k
... | yes _ = (N (suc k) ∸ properSum (suc k) (λ e → e * table N k e)) / suc k
... | no  _ = table N k d

recover : (ℕ → ℕ) → ℕ → ℕ
recover N n = table N n n

module _ (N B : ℕ → ℕ) (count : ∀ n → 1 ≤ n → N n ≡ divisorSum n (λ d → d * B d)) where

  private
    weighted : ℕ → ℕ
    weighted d = d * B d

    table-correct : ∀ k d → 1 ≤ d → d ≤ k → table N k d ≡ B d
    table-correct zero d 1≤d d≤0 = contradiction (≤-trans 1≤d d≤0) λ ()
    table-correct (suc k) d 1≤d d≤ with d ℕP.≟ suc k
    ... | no d≢ = table-correct k d 1≤d (ℕP.≤-pred (ℕP.≤∧≢⇒< d≤ d≢))
    ... | yes refl =
      let S  = properSum (suc k) weighted
          p  : properSum (suc k) (λ e → e * table N k e) ≡ S
          p  = properSum-cong k λ e 1≤e e≤k → cong (e *_) (table-correct k e 1≤e e≤k)
          nN : N (suc k) ≡ S + suc k * B (suc k)
          nN = trans (count (suc k) (s≤s z≤n)) (divisorSum-suc k weighted)
      in trans (cong (λ t → (N (suc k) ∸ t) / suc k) p)
         (trans (cong (λ t → (t ∸ S) / suc k) nN)
         (trans (cong (_/ suc k) (m+n∸m≡n S (suc k * B (suc k))))
         (trans (cong (_/ suc k) (ℕP.*-comm (suc k) (B (suc k))))
                (m*n/n≡m (B (suc k)) (suc k)))))

  -- The recursion recovers every B(n), n ≥ 1, from N.
  recover-correct : ∀ n → 1 ≤ n → recover N n ≡ B n
  recover-correct n 1≤n = table-correct n n 1≤n ≤-refl

  -- Integrality: n divides N(n) ∸ Σ_{d∣n, d<n} d·B(d), since the
  -- difference is n·B(n).
  primitive-count : ∀ k → N (suc k) ∸ properSum (suc k) weighted ≡ suc k * B (suc k)
  primitive-count k =
    trans (cong (_∸ properSum (suc k) weighted) (trans (count (suc k) (s≤s z≤n)) (divisorSum-suc k weighted)))
          (m+n∸m≡n (properSum (suc k) weighted) (suc k * B (suc k)))
