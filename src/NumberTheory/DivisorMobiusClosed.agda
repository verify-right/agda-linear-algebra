{-# OPTIONS --safe --without-K #-}
-- The Möbius function on divisors and the closed form of Möbius inversion.
--
-- Over a commutative monoid, `D n g` is Σ_{d∣n} g(d) with the divisors 1 ≤ d ≤ n.
--   `reindex`:   Σ_{e∣n} Σ_{d∣e} g(d, e/d) = Σ_{d∣n} Σ_{k∣n/d} g(d, k);
--   `exchange`:  Σ_{d∣n} Σ_{k∣n/d} g(d, k) = Σ_{k∣n} Σ_{d∣n/k} g(d, k);
--   `flip`:      Σ_{d∣n} g(d, n/d) = Σ_{d∣n} g(n/d, d).
-- `μ : ℕ → ℤ` is defined as the inverse of the constant 1 under Dirichlet convolution:
--   `μ-sum`:     Σ_{d∣n} μ(d) = [n = 1] for n ≥ 1;
--   `inversion`: F(n) = Σ_{d∣n} f(d) for all n ≥ 1 gives f(n) = Σ_{d∣n} μ(n/d)·F(d);
--   `closed`:    N(n) = Σ_{d∣n} d·B(d) gives n·B(n) = Σ_{d∣n} μ(n/d)·N(d).
-- `closed-orbits` and `closed-points` apply `closed` to a Frobenius set (`NumberTheory.FrobeniusSet`) and to the
-- extension point counts of a Frobenius-stable set (`NumberTheory.ExtensionPoints`).
-- The values of μ on prime factorisations ((−1)ᵏ on a product of k distinct primes, 0 otherwise) are not proved here.
-- Reference: G. H. Hardy and E. M. Wright, An Introduction to the Theory of Numbers, 6th ed., 2008, Theorems 263
--   and 266; R. P. Stanley, Enumerative Combinatorics, Vol. 1, 2nd ed., 2012, Proposition 3.7.1 and Example 3.8.4,
--   https://math.mit.edu/~rstan/ec/ec1.pdf.
module NumberTheory.DivisorMobiusClosed where

open import Level using (0ℓ)
open import Algebra.Bundles using (CommutativeMonoid)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n; _/_; NonZero; >-nonZero)
  renaming (_+_ to _+ℕ_; _*_ to _*ℕ_)
import Data.Nat.Properties as NP
open import Data.Nat.DivMod using (m*n/n≡m)
open import Data.Nat.Divisibility
  using (_∣_; divides; _∣?_; ∣-refl; ∣⇒≤; ∣-trans; m∣m*n; *-monoʳ-∣; *-cancelˡ-∣)
open import Data.Integer.Base using (ℤ; +_; 0ℤ; 1ℤ; _+_; _*_; _-_; -_)
import Data.Integer.Properties as ℤP
open import Data.Fin.Base using (Fin)
open import Data.Bool.Base using (Bool)
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation using (¬_; contradiction)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Data.Fin.Permutation using (Permutation)
import NumberTheory.DivisorMobius as Divisor
import NumberTheory.FrobeniusSet as FrobeniusSet
import NumberTheory.ExtensionPoints as ExtensionPoints

-- n / d, with n / 0 = 0.
quo : ℕ → ℕ → ℕ
quo n zero = 0
quo n (suc d) = n / suc d

quo-exact : ∀ q d → 1 ≤ d → quo (q *ℕ d) d ≡ q
quo-exact q (suc d) _ = m*n/n≡m q (suc d)

-- A divisor d of n ≥ 1 has a quotient q ≥ 1 with quo n d = q.
record Cofactor (n d : ℕ) : Set where
  field
    q : ℕ
    1≤q : 1 ≤ q
    product : n ≡ d *ℕ q
    quo≡ : quo n d ≡ q

cofactor : ∀ {n d} → 1 ≤ n → 1 ≤ d → d ∣ n → Cofactor n d
cofactor {n} {d} 1≤n 1≤d (divides zero e) = contradiction (subst (1 ≤_) e 1≤n) λ ()
cofactor {n} {d} 1≤n 1≤d (divides (suc q) e) = record
  { q = suc q ; 1≤q = s≤s z≤n ; product = trans e (NP.*-comm (suc q) d)
  ; quo≡ = trans (cong (λ m → quo m d) e) (quo-exact (suc q) d 1≤d) }

1≤-factorˡ : ∀ a b {n} → 1 ≤ n → n ≡ a *ℕ b → 1 ≤ a
1≤-factorˡ zero b 1≤n e = subst (1 ≤_) e 1≤n
1≤-factorˡ (suc a) b _ _ = s≤s z≤n

------------------------------------------------------------------------
-- Divisor sums in a commutative monoid.

module DivisorSums {c ℓ} (M : CommutativeMonoid c ℓ) where

  open CommutativeMonoid M renaming (refl to ≈-refl; sym to ≈-sym; trans to ≈-trans)
  open import Algebra.Properties.CommutativeSemigroup commutativeSemigroup using (interchange)

  Σ≤ : ℕ → (ℕ → Carrier) → Carrier
  Σ≤ zero g = ε
  Σ≤ (suc k) g = Σ≤ k g ∙ g (suc k)

  Σ≤-cong : ∀ k {g h} → (∀ d → 1 ≤ d → d ≤ k → g d ≈ h d) → Σ≤ k g ≈ Σ≤ k h
  Σ≤-cong zero e = ≈-refl
  Σ≤-cong (suc k) e = ∙-cong (Σ≤-cong k λ d 1≤d d≤k → e d 1≤d (NP.m≤n⇒m≤1+n d≤k)) (e (suc k) (s≤s z≤n) NP.≤-refl)

  Σ≤-zero : ∀ k {g} → (∀ d → 1 ≤ d → d ≤ k → g d ≈ ε) → Σ≤ k g ≈ ε
  Σ≤-zero zero e = ≈-refl
  Σ≤-zero (suc k) e = ≈-trans (∙-cong (Σ≤-zero k λ d 1≤d d≤k → e d 1≤d (NP.m≤n⇒m≤1+n d≤k))
    (e (suc k) (s≤s z≤n) NP.≤-refl)) (identityˡ ε)

  Σ≤-point : ∀ k c {g} → 1 ≤ c → c ≤ k → (∀ d → 1 ≤ d → d ≤ k → d ≢ c → g d ≈ ε) → Σ≤ k g ≈ g c
  Σ≤-point zero c 1≤c c≤0 _ = contradiction (NP.≤-trans 1≤c c≤0) λ ()
  Σ≤-point (suc k) c {g} 1≤c c≤ e with c NP.≟ suc k
  ... | yes refl = ≈-trans (∙-cong (Σ≤-zero k λ d 1≤d d≤k → e d 1≤d (NP.m≤n⇒m≤1+n d≤k) (NP.<⇒≢ (s≤s d≤k)))
          ≈-refl) (identityˡ _)
  ... | no c≢ = ≈-trans (∙-cong (Σ≤-point k c 1≤c (NP.≤-pred (NP.≤∧≢⇒< c≤ c≢))
          λ d 1≤d d≤k → e d 1≤d (NP.m≤n⇒m≤1+n d≤k))
          (e (suc k) (s≤s z≤n) NP.≤-refl λ eq → c≢ (sym eq))) (identityʳ _)

  Σ≤-extend : ∀ {k l g} → k ≤ l → (∀ d → k < d → g d ≈ ε) → Σ≤ l g ≈ Σ≤ k g
  Σ≤-extend {k} {zero} z≤n _ = ≈-refl
  Σ≤-extend {k} {suc l} {g} k≤ e with NP.m≤n⇒m<n∨m≡n k≤
  ... | inj₂ refl = ≈-refl
  ... | inj₁ (s≤s k≤l) = ≈-trans (∙-cong (Σ≤-extend k≤l e) (e (suc l) (s≤s k≤l))) (identityʳ _)

  Σ≤-∙ : ∀ k g h → Σ≤ k (λ d → g d ∙ h d) ≈ Σ≤ k g ∙ Σ≤ k h
  Σ≤-∙ zero g h = ≈-sym (identityˡ ε)
  Σ≤-∙ (suc k) g h = ≈-trans (∙-cong (Σ≤-∙ k g h) ≈-refl) (interchange _ _ _ _)

  Σ≤-swap : ∀ a b (g : ℕ → ℕ → Carrier) → Σ≤ a (λ i → Σ≤ b (g i)) ≈ Σ≤ b (λ j → Σ≤ a (λ i → g i j))
  Σ≤-swap zero b g = ≈-sym (Σ≤-zero b λ _ _ _ → ≈-refl)
  Σ≤-swap (suc a) b g = ≈-trans (∙-cong (Σ≤-swap a b g) ≈-refl)
    (≈-sym (Σ≤-∙ b (λ j → Σ≤ a (λ i → g i j)) (g (suc a))))

  -- x when the proposition holds, ε otherwise.
  when : ∀ {P : Set} → Dec P → Carrier → Carrier
  when (yes _) x = x
  when (no _) _ = ε

  when-yes : ∀ {P : Set} (p? : Dec P) {x} → P → when p? x ≈ x
  when-yes (yes _) _ = ≈-refl
  when-yes (no ¬p) p = contradiction p ¬p

  when-no : ∀ {P : Set} (p? : Dec P) {x} → ¬ P → when p? x ≈ ε
  when-no (yes p) ¬p = contradiction p ¬p
  when-no (no _) _ = ≈-refl

  when-cong : ∀ {P : Set} (p? : Dec P) {x y} → (P → x ≈ y) → when p? x ≈ when p? y
  when-cong (yes p) e = e p
  when-cong (no _) _ = ≈-refl

  when-iff : ∀ {P Q : Set} (p? : Dec P) (q? : Dec Q) {x} → (P → Q) → (Q → P) → when p? x ≈ when q? x
  when-iff (yes p) q? f _ = ≈-sym (when-yes q? (f p))
  when-iff (no ¬p) q? _ g = ≈-sym (when-no q? λ q → ¬p (g q))

  -- Σ_{d∣n} g d.
  D : ℕ → (ℕ → Carrier) → Carrier
  D n g = Σ≤ n (λ d → when (d ∣? n) (g d))

  D-cong : ∀ n {g h} → (∀ d → 1 ≤ d → d ∣ n → g d ≈ h d) → D n g ≈ D n h
  D-cong n e = Σ≤-cong n λ d 1≤d _ → when-cong (d ∣? n) (e d 1≤d)

  private
    rectangle : ℕ → (ℕ → ℕ → Carrier) → Carrier
    rectangle n g = Σ≤ n λ d → Σ≤ n λ k → when (d *ℕ k ∣? n) (g d k)

    nested : ∀ n (g : ℕ → ℕ → Carrier) → 1 ≤ n → D n (λ d → D (quo n d) (g d)) ≈ rectangle n g
    nested n g 1≤n = Σ≤-cong n λ d 1≤d _ → row d 1≤d (d ∣? n)
      where
      row : ∀ d → 1 ≤ d → (p : Dec (d ∣ n)) → when p (D (quo n d) (g d)) ≈ Σ≤ n (λ k → when (d *ℕ k ∣? n) (g d k))
      row d 1≤d (no ¬d∣n) = ≈-sym (Σ≤-zero n λ k _ _ → when-no (d *ℕ k ∣? n) λ dk → ¬d∣n (∣-trans (m∣m*n k) dk))
      row d@(suc d′) 1≤d (yes d∣n) = ≈-trans (reflexive (cong (λ m → D m (g d)) quo≡))
        (≈-trans (≈-sym (Σ≤-extend q≤n beyond))
          (Σ≤-cong n λ k _ _ → when-iff (k ∣? q) (d *ℕ k ∣? n)
             (λ k∣q → subst (d *ℕ k ∣_) (sym product) (*-monoʳ-∣ d k∣q))
             (λ dk∣n → *-cancelˡ-∣ d (subst (d *ℕ k ∣_) product dk∣n))))
        where
        open Cofactor (cofactor 1≤n 1≤d d∣n)
        q≤n : q ≤ n
        q≤n = subst (q ≤_) (sym product) (NP.m≤n*m q d)
        beyond : ∀ k → q < k → when (k ∣? q) (g d k) ≈ ε
        beyond k q<k = when-no (k ∣? q) λ k∣q → NP.<⇒≱ q<k (∣⇒≤ {{>-nonZero 1≤q}} k∣q)

    -- Σ_{d∣e} g d (e/d) = Σ_{d k = e} g d k.
    fibre : ∀ n e (g : ℕ → ℕ → Carrier) → 1 ≤ e → e ≤ n →
      D e (λ d → g d (quo e d)) ≈ Σ≤ n (λ d → Σ≤ n λ k → when (d *ℕ k NP.≟ e) (g d k))
    fibre n e g 1≤e e≤n = ≈-sym (≈-trans (Σ≤-extend e≤n beyond) (Σ≤-cong e λ d 1≤d d≤e → row d 1≤d d≤e (d ∣? e)))
      where
      beyond : ∀ d → e < d → Σ≤ n (λ k → when (d *ℕ k NP.≟ e) (g d k)) ≈ ε
      beyond d e<d = Σ≤-zero n λ k 1≤k _ → when-no (d *ℕ k NP.≟ e) λ dk≡e →
        NP.<⇒≱ e<d (subst (d ≤_) dk≡e (NP.m≤m*n d k {{>-nonZero 1≤k}}))
      row : ∀ d → 1 ≤ d → d ≤ e → (p : Dec (d ∣ e)) →
        Σ≤ n (λ k → when (d *ℕ k NP.≟ e) (g d k)) ≈ when p (g d (quo e d))
      row d 1≤d _ (no ¬d∣e) = Σ≤-zero n λ k _ _ → when-no (d *ℕ k NP.≟ e) λ dk≡e →
        ¬d∣e (subst (d ∣_) dk≡e (m∣m*n k))
      row d@(suc d′) 1≤d _ (yes d∣e) = ≈-trans
        (Σ≤-point n q 1≤q (NP.≤-trans q≤e e≤n) λ k _ _ k≢q → when-no (d *ℕ k NP.≟ e) λ dk≡e →
          k≢q (NP.*-cancelˡ-≡ k q d (trans dk≡e product)))
        (≈-trans (when-yes (d *ℕ q NP.≟ e) (sym product)) (reflexive (cong (g d) (sym quo≡))))
        where
        open Cofactor (cofactor 1≤e 1≤d d∣e)
        q≤e : q ≤ e
        q≤e = subst (q ≤_) (sym product) (NP.m≤n*m q d)

  reindex : ∀ n (g : ℕ → ℕ → Carrier) → D n (λ e → D e (λ d → g d (quo e d))) ≈ D n (λ d → D (quo n d) (g d))
  reindex zero g = ≈-refl
  reindex n@(suc _) g = ≈-trans (Σ≤-cong n λ e 1≤e e≤n → outer e 1≤e e≤n (e ∣? n))
    (≈-trans (Σ≤-swap n n _) (≈-trans (Σ≤-cong n λ d 1≤d _ → ≈-trans (Σ≤-swap n n _)
       (Σ≤-cong n λ k 1≤k _ → collect d k 1≤d 1≤k))
    (≈-sym (nested n g (s≤s z≤n)))))
    where
    outer : ∀ e → 1 ≤ e → e ≤ n → (p : Dec (e ∣ n)) → when p (D e (λ d → g d (quo e d))) ≈
      Σ≤ n (λ d → Σ≤ n λ k → when (e ∣? n) (when (d *ℕ k NP.≟ e) (g d k)))
    outer e 1≤e e≤n (yes e∣n) = ≈-trans (fibre n e g 1≤e e≤n)
      (Σ≤-cong n λ d _ _ → Σ≤-cong n λ k _ _ → ≈-sym (when-yes (e ∣? n) e∣n))
    outer e _ _ (no ¬e∣n) = ≈-sym (Σ≤-zero n λ d _ _ → Σ≤-zero n λ k _ _ → when-no (e ∣? n) ¬e∣n)
    collect : ∀ d k → 1 ≤ d → 1 ≤ k →
      Σ≤ n (λ e → when (e ∣? n) (when (d *ℕ k NP.≟ e) (g d k))) ≈ when (d *ℕ k ∣? n) (g d k)
    collect d k 1≤d 1≤k = by (d *ℕ k ∣? n)
      where
      by : (p : Dec (d *ℕ k ∣ n)) → Σ≤ n (λ e → when (e ∣? n) (when (d *ℕ k NP.≟ e) (g d k))) ≈ when p (g d k)
      by (yes dk∣n) = ≈-trans
        (Σ≤-point n (d *ℕ k) (NP.*-mono-≤ 1≤d 1≤k) (∣⇒≤ dk∣n) λ e _ _ e≢ →
          ≈-trans (when-cong (e ∣? n) (λ _ → when-no (d *ℕ k NP.≟ e) λ eq → e≢ (sym eq))) (zero-when (e ∣? n)))
        (≈-trans (when-yes (d *ℕ k ∣? n) dk∣n) (when-yes (d *ℕ k NP.≟ d *ℕ k) refl))
        where
        zero-when : ∀ {P : Set} (p? : Dec P) → when p? ε ≈ ε
        zero-when (yes _) = ≈-refl
        zero-when (no _) = ≈-refl
      by (no ¬dk) = Σ≤-zero n λ e _ _ → help e (e ∣? n)
        where
        help : ∀ e (p : Dec (e ∣ n)) → when p (when (d *ℕ k NP.≟ e) (g d k)) ≈ ε
        help e (yes e∣n) = when-no (d *ℕ k NP.≟ e) λ eq → ¬dk (subst (_∣ n) (sym eq) e∣n)
        help e (no _) = ≈-refl

  exchange : ∀ n (g : ℕ → ℕ → Carrier) → D n (λ d → D (quo n d) (g d)) ≈ D n (λ k → D (quo n k) (λ d → g d k))
  exchange zero g = ≈-refl
  exchange n@(suc _) g = ≈-trans (nested n g (s≤s z≤n))
    (≈-trans (Σ≤-swap n n _)
    (≈-trans (Σ≤-cong n λ k _ _ → Σ≤-cong n λ d _ _ → when-iff (d *ℕ k ∣? n) (k *ℕ d ∣? n)
               (subst (_∣ n) (NP.*-comm d k)) (subst (_∣ n) (NP.*-comm k d)))
    (≈-sym (nested n (λ k d → g d k) (s≤s z≤n)))))

  flip : ∀ n (g : ℕ → ℕ → Carrier) → D n (λ d → g d (quo n d)) ≈ D n (λ d → g (quo n d) d)
  flip zero g = ≈-refl
  flip n@(suc _) g = ≈-trans (fibre n n g (s≤s z≤n) NP.≤-refl)
    (≈-trans (Σ≤-swap n n _)
    (≈-trans (Σ≤-cong n λ k _ _ → Σ≤-cong n λ d _ _ → when-iff (d *ℕ k NP.≟ n) (k *ℕ d NP.≟ n)
               (trans (NP.*-comm k d)) (trans (NP.*-comm d k)))
    (≈-sym (fibre n n (λ d k → g k d) (s≤s z≤n) NP.≤-refl))))

------------------------------------------------------------------------
-- The Möbius function.

open DivisorSums ℤP.+-0-commutativeMonoid public
  using () renaming (Σ≤ to Σℤ; D to Dℤ; D-cong to Dℤ-cong; when to whenℤ)
private module Z = DivisorSums ℤP.+-0-commutativeMonoid

-- δ n = [n = 1].
δ : ℕ → ℤ
δ n = whenℤ (n NP.≟ 1) 1ℤ

private
  table : ℕ → ℕ → ℤ
  table zero d = 0ℤ
  table (suc k) d with d NP.≟ suc k
  ... | yes _ = δ (suc k) - Σℤ k (λ e → whenℤ (e ∣? suc k) (table k e))
  ... | no _ = table k d

μ : ℕ → ℤ
μ n = table n n

private
  table-stable : ∀ k d → 1 ≤ d → d ≤ k → table k d ≡ μ d
  table-stable zero d 1≤d d≤0 = contradiction (NP.≤-trans 1≤d d≤0) λ ()
  table-stable (suc k) d 1≤d d≤ with d NP.≟ suc k in eq
  ... | yes refl rewrite eq = refl
  ... | no d≢ = table-stable k d 1≤d (NP.≤-pred (NP.≤∧≢⇒< d≤ d≢))

  μ-suc : ∀ k → μ (suc k) ≡ δ (suc k) - Σℤ k (λ e → whenℤ (e ∣? suc k) (μ e))
  μ-suc k with suc k NP.≟ suc k
  ... | yes _ = cong (λ t → δ (suc k) - t) (Z.Σ≤-cong k λ e 1≤e e≤k →
          Z.when-cong (e ∣? suc k) λ _ → table-stable k e 1≤e e≤k)
  ... | no ne = contradiction refl ne

μ-sum : ∀ n → 1 ≤ n → Dℤ n μ ≡ δ n
μ-sum (suc k) _ = trans (cong (λ t → S + t) (trans (Z.when-yes (suc k ∣? suc k) ∣-refl) (μ-suc k)))
  (trans (ℤP.+-comm S (δ (suc k) - S)) (trans (ℤP.+-assoc (δ (suc k)) (- S) S)
    (trans (cong (λ t → δ (suc k) + t) (ℤP.+-inverseˡ S)) (ℤP.+-identityʳ _))))
  where
  S = Σℤ k (λ e → whenℤ (e ∣? suc k) (μ e))

private
  *-distrib-Σ : ∀ x k g → x * Σℤ k g ≡ Σℤ k (λ d → x * g d)
  *-distrib-Σ x zero g = ℤP.*-zeroʳ x
  *-distrib-Σ x (suc k) g = trans (ℤP.*-distribˡ-+ x (Σℤ k g) (g (suc k))) (cong (λ t → t + x * g (suc k)) (*-distrib-Σ x k g))

  *-distrib-D : ∀ x n g → x * Dℤ n g ≡ Dℤ n (λ d → x * g d)
  *-distrib-D x n g = trans (*-distrib-Σ x n _) (Z.Σ≤-cong n λ d _ _ → push (d ∣? n))
    where
    push : ∀ {d} (p : Dec (d ∣ n)) → x * whenℤ p (g d) ≡ whenℤ p (x * g d)
    push (yes _) = refl
    push (no _) = ℤP.*-zeroʳ x

-- Möbius inversion: f n = Σ_{d∣n} μ d · F (n/d).
inversion′ : ∀ (f F : ℕ → ℤ) → (∀ n → 1 ≤ n → F n ≡ Dℤ n f) →
             ∀ n → 1 ≤ n → f n ≡ Dℤ n (λ d → μ d * F (quo n d))
inversion′ f F eq n 1≤n = sym (trans (Z.D-cong n expand)
  (trans (Z.exchange n (λ d k → μ d * f k))
  (trans (Z.D-cong n collect) point)))
  where
  expand : ∀ d → 1 ≤ d → d ∣ n → μ d * F (quo n d) ≡ Dℤ (quo n d) (λ k → μ d * f k)
  expand d 1≤d d∣n = trans (cong (λ t → μ d * t) (eq (quo n d) (subst (1 ≤_) (sym quo≡) 1≤q)))
    (*-distrib-D (μ d) (quo n d) f)
    where open Cofactor (cofactor 1≤n 1≤d d∣n)
  collect : ∀ k → 1 ≤ k → k ∣ n → Dℤ (quo n k) (λ d → μ d * f k) ≡ δ (quo n k) * f k
  collect k 1≤k k∣n = trans (Z.D-cong (quo n k) λ d _ _ → ℤP.*-comm (μ d) (f k))
    (trans (sym (*-distrib-D (f k) (quo n k) μ))
    (trans (cong (λ t → f k * t) (μ-sum (quo n k) (subst (1 ≤_) (sym quo≡) 1≤q))) (ℤP.*-comm (f k) _)))
    where open Cofactor (cofactor 1≤n 1≤k k∣n)
  other : ∀ k → 1 ≤ k → k ≢ n → (p : Dec (k ∣ n)) → whenℤ p (δ (quo n k) * f k) ≡ 0ℤ
  other k 1≤k k≢n (no _) = refl
  other k 1≤k k≢n (yes k∣n) = trans (cong (λ t → t * f k) (Z.when-no (quo n k NP.≟ 1) λ q≡1 →
      k≢n (sym (trans product (trans (cong (k *ℕ_) (trans (sym quo≡) q≡1)) (NP.*-identityʳ k))))))
    (ℤP.*-zeroˡ (f k))
    where open Cofactor (cofactor 1≤n 1≤k k∣n)
  quo-self : quo n n ≡ 1
  quo-self = trans (cong (λ m → quo m n) (sym (NP.*-identityˡ n))) (quo-exact 1 n 1≤n)
  point : Dℤ n (λ k → δ (quo n k) * f k) ≡ f n
  point = trans (Z.Σ≤-point n n 1≤n NP.≤-refl λ k 1≤k _ k≢n → other k 1≤k k≢n (k ∣? n))
    (trans (Z.when-yes (n ∣? n) ∣-refl)
    (trans (cong (λ t → t * f n) (Z.when-yes (quo n n NP.≟ 1) quo-self)) (ℤP.*-identityˡ (f n))))

inversion : ∀ (f F : ℕ → ℤ) → (∀ n → 1 ≤ n → F n ≡ Dℤ n f) →
            ∀ n → 1 ≤ n → f n ≡ Dℤ n (λ d → μ (quo n d) * F d)
inversion f F eq n 1≤n = trans (inversion′ f F eq n 1≤n) (Z.flip n (λ a b → μ a * F b))

------------------------------------------------------------------------
-- Counts of closed points.

-- The ℕ-valued divisor sum, in ℤ.
cast-divisorSum : ∀ n f → + Divisor.divisorSum n f ≡ Dℤ n (λ d → + f d)
cast-divisorSum n f = trans (cast n (Divisor.restrict n f)) (Z.Σ≤-cong n λ d _ _ → term d (d ∣? n))
  where
  cast : ∀ k g → + Divisor.Σ≤ k g ≡ Σℤ k (λ d → + g d)
  cast zero g = refl
  cast (suc k) g = cong (λ t → t + (+ g (suc k))) (cast k g)
  term : ∀ d (p : Dec (d ∣ n)) → + Divisor.restrict n f d ≡ whenℤ p (+ f d)
  term d (yes d∣n) = cong +_ (Divisor.restrict-yes n f d∣n)
  term d (no ¬d∣n) = cong +_ (Divisor.restrict-no n f ¬d∣n)

-- n·B n = Σ_{d∣n} μ(n/d)·N d.
closed : ∀ (N B : ℕ → ℕ) → (∀ n → 1 ≤ n → N n ≡ Divisor.divisorSum n (λ d → d *ℕ B d)) →
         ∀ n → 1 ≤ n → + (n *ℕ B n) ≡ Dℤ n (λ d → μ (quo n d) * + N d)
closed N B count = inversion (λ d → + (d *ℕ B d)) (λ d → + N d)
  λ n 1≤n → trans (cong +_ (count n 1≤n)) (cast-divisorSum n (λ d → d *ℕ B d))

closed-orbits : ∀ {m} (σ : Permutation m m) → let open FrobeniusSet σ in
                ∀ n → 1 ≤ n → + (n *ℕ B n) ≡ Dℤ n (λ d → μ (quo n d) * + N d)
closed-orbits σ = closed (FrobeniusSet.N σ) (FrobeniusSet.B σ) (FrobeniusSet.fixed-count σ)

closed-points : ∀ {Q : ℕ} (φ ψ : Fin Q → Fin Q) (φψ : ∀ x → φ (ψ x) ≡ x) (ψφ : ∀ x → ψ (φ x) ≡ x)
                (p : Fin Q → Bool) (stable : ∀ x → p (φ x) ≡ p x) →
                let open ExtensionPoints.Stable φ ψ φψ ψφ p stable in
                ∀ n → 1 ≤ n → + (n *ℕ B n) ≡ Dℤ n (λ d → μ (quo n d) * + count d)
closed-points φ ψ φψ ψφ p stable = closed S.count S.B S.count-divisors
  where module S = ExtensionPoints.Stable φ ψ φψ ψφ p stable
