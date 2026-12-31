{-# OPTIONS --safe --without-K #-}
-- Closed points of a finite set with a permutation σ (a "Frobenius set").
--
-- Model: X = Fin m and σ a permutation of X. For a curve over 𝔽_q, X is a
-- finite set of geometric points and σ the q-power Frobenius; a closed
-- point of degree d is a σ-orbit of size d.
--
-- Definitions:
--   * `deg x`, the least t ≥ 1 with σ^t x = x (the size of the orbit of x);
--   * `N n`, the number of fixed points of σ^n;
--   * `Exact d`, the number of points of degree d;
--   * `B d`, the number of orbits of size d, counted by their least element
--     (`Rep x`: x has the smallest index in its orbit).
-- Results:
--   * `fixed⇒deg∣`, `deg∣⇒fixed`: σ^n x = x ⇔ deg x ∣ n;
--   * `deg-iter`: deg is constant on orbits;
--   * `rep-unique`: each orbit has exactly one least element, so
--     `exact-count`: Exact n = n · B n (each orbit of size n has n points);
--   * `fixed-count`: N n = Σ_{d∣n} d · B d for n ≥ 1;
--   * `recover-orbits`: B n = `recover N n`, computed from N(1), …, N(n)
--     by divisor-lattice inversion (`NumberTheory.DivisorMobius`); the
--     recovered numbers are counts, hence natural numbers, and
--     `primitive-divisible` gives n ∣ N n ∸ Σ_{d∣n, d<n} d · B d.
-- The least period exists by the pigeonhole principle applied to
-- x, σx, …, σ^m x and injectivity of σ.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Theorem 3.25 and its proof (counting monic irreducible polynomials by
--   N_n = Σ_{d∣n} d · B_d and Möbius inversion);
--   K. Ireland and M. Rosen, A Classical Introduction to Modern Number
--   Theory, 2nd ed., 1990, Chapter 7, §2.
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Permutation using (Permutation)
module NumberTheory.FrobeniusSet {m : ℕ} (σ : Permutation m m) where

open import Data.Nat.Base
  using (zero; suc; _+_; _*_; _∸_; _≤_; _<_; s≤s; z≤n; _%_; _/_)
import Data.Nat.Properties as ℕP
open import Data.Nat.DivMod using (m≡m%n+[m/n]*n; m%n<n)
open import Data.Nat.Divisibility using (_∣_; divides; m%n≡0⇒n∣m; ∣-antisym; ∣⇒≤)
open import Data.Fin.Base using (Fin; toℕ; fromℕ<) renaming (zero to fz; suc to fs)
import Data.Fin.Properties as FP
open import Data.Fin.Permutation using (_⟨$⟩ʳ_; _⟨$⟩ˡ_; inverseˡ; _∘ₚ_; id)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation using (¬_; contradiction)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (Semiring)
open import Algebra.Properties.Semiring.Sum ℕP.+-*-semiring
  using (sum; sum-cong-≗; ∑-comm; sum-permute; ∑-distrib-+)
open import NumberTheory.DivisorMobius

------------------------------------------------------------------------
-- Iteration

s : Fin m → Fin m
s x = σ ⟨$⟩ʳ x

iter : ℕ → Fin m → Fin m
iter zero    x = x
iter (suc k) x = s (iter k x)

iter-+ : ∀ a b x → iter (a + b) x ≡ iter a (iter b x)
iter-+ zero    b x = refl
iter-+ (suc a) b x = cong s (iter-+ a b x)

iter-s : ∀ k x → iter k (s x) ≡ s (iter k x)
iter-s k x = trans (sym (iter-+ k 1 x)) (cong (λ t → iter t x) (ℕP.+-comm k 1))

s-injective : ∀ {x y} → s x ≡ s y → x ≡ y
s-injective e = trans (sym (inverseˡ σ)) (trans (cong (σ ⟨$⟩ˡ_) e) (inverseˡ σ))

iter-injective : ∀ k {x y} → iter k x ≡ iter k y → x ≡ y
iter-injective zero    e = e
iter-injective (suc k) e = iter-injective k (s-injective e)

-- σ^k as a permutation.
power : ℕ → Permutation m m
power zero    = id
power (suc k) = power k ∘ₚ σ

power-apply : ∀ k x → power k ⟨$⟩ʳ x ≡ iter k x
power-apply zero    x = refl
power-apply (suc k) x = cong s (power-apply k x)

------------------------------------------------------------------------
-- The least period

private
  gap : ∀ a b → a < b → Σ ℕ λ k → b ≡ a + suc k
  gap zero    (suc k) _         = k , refl
  gap (suc a) (suc b) (s≤s a<b) = let k , e = gap a b a<b in k , cong suc e

  -- Some positive power of σ fixes x.
  period : ∀ x → Σ ℕ λ k → iter (suc k) x ≡ x
  period x with FP.pigeonhole (ℕP.n<1+n m) (λ (i : Fin (suc m)) → iter (toℕ i) x)
  ... | i , j , i<j , e with gap (toℕ i) (toℕ j) i<j
  ...   | k , b≡ = k , sym (iter-injective (toℕ i)
                     (trans e (trans (cong (λ t → iter t x) b≡) (iter-+ (toℕ i) (suc k) x))))

  Least : (ℕ → Set) → ℕ → Set
  Least P n = P (suc n) × (∀ j → j < n → ¬ P (suc j))

  search : {P : ℕ → Set} → (∀ n → Dec (P n)) → ∀ K →
           (Σ ℕ (Least P)) ⊎ (∀ j → j ≤ K → ¬ P (suc j))
  search P? zero with P? 1
  ... | yes p = inj₁ (0 , p , λ _ ())
  ... | no ¬p = inj₂ λ { zero _ → ¬p }
  search P? (suc K) with search P? K
  ... | inj₁ r = inj₁ r
  ... | inj₂ none with P? (suc (suc K))
  ...   | yes p = inj₁ (suc K , p , λ j j<sK → none j (ℕP.≤-pred j<sK))
  ...   | no ¬p = inj₂ λ j j≤ → case (ℕP.m≤n⇒m<n∨m≡n j≤) ¬p none
    where
    case : ∀ {j} → j < suc K ⊎ j ≡ suc K → _ → (∀ j → j ≤ K → _) → _
    case (inj₁ j<) _  none′ = none′ _ (ℕP.≤-pred j<)
    case (inj₂ refl) ¬q _   = ¬q

  least : {P : ℕ → Set} → (∀ n → Dec (P n)) → ∀ K → P (suc K) → Σ ℕ (Least P)
  least P? K p with search P? K
  ... | inj₁ r    = r
  ... | inj₂ none = contradiction p (none K ℕP.≤-refl)

  minimal : ∀ x → Σ ℕ (Least (λ t → iter t x ≡ x))
  minimal x = least (λ t → iter t x FP.≟ x) (proj₁ (period x)) (proj₂ (period x))

-- The degree of x: the size of its orbit.
deg : Fin m → ℕ
deg x = suc (proj₁ (minimal x))

deg-fixed : ∀ x → iter (deg x) x ≡ x
deg-fixed x = proj₁ (proj₂ (minimal x))

deg-minimal : ∀ x t → 1 ≤ t → t < deg x → iter t x ≢ x
deg-minimal x (suc j) _ t< = proj₂ (proj₂ (minimal x)) j (ℕP.≤-pred t<)

iter-multiple : ∀ {n x} → iter n x ≡ x → ∀ q → iter (q * n) x ≡ x
iter-multiple f zero    = refl
iter-multiple {n} {x} f (suc q) =
  trans (iter-+ n (q * n) x) (trans (cong (iter n) (iter-multiple f q)) f)

periodic : ∀ x a → iter a x ≡ iter (a % deg x) x
periodic x a =
  trans (cong (λ t → iter t x) (m≡m%n+[m/n]*n a (deg x)))
        (trans (iter-+ (a % deg x) ((a / deg x) * deg x) x)
               (cong (iter (a % deg x)) (iter-multiple (deg-fixed x) (a / deg x))))

fixed⇒deg∣ : ∀ {n x} → iter n x ≡ x → deg x ∣ n
fixed⇒deg∣ {n} {x} f = by-remainder (n % deg x) refl
  where
  r-fixed : iter (n % deg x) x ≡ x
  r-fixed = trans (sym (periodic x n)) f
  by-remainder : ∀ r → r ≡ n % deg x → deg x ∣ n
  by-remainder zero    e = m%n≡0⇒n∣m n (deg x) (sym e)
  by-remainder (suc r) e = contradiction (subst (λ t → iter t x ≡ x) (sym e) r-fixed)
    (deg-minimal x (suc r) (s≤s z≤n) (subst (_< deg x) (sym e) (m%n<n n (deg x))))

deg∣⇒fixed : ∀ {n x} → deg x ∣ n → iter n x ≡ x
deg∣⇒fixed {x = x} (divides q refl) = iter-multiple (deg-fixed x) q

deg-s : ∀ x → deg (s x) ≡ deg x
deg-s x = ∣-antisym (fixed⇒deg∣ (trans (iter-s (deg x) x) (cong s (deg-fixed x))))
                    (fixed⇒deg∣ (s-injective (trans (sym (iter-s (deg (s x)) x)) (deg-fixed (s x)))))

deg-iter : ∀ i x → deg (iter i x) ≡ deg x
deg-iter zero    x = refl
deg-iter (suc i) x = trans (deg-s (iter i x)) (deg-iter i x)

-- The points x, σx, …, σ^(deg x − 1) x are distinct.
orbit-distinct : ∀ x {i j} → i < deg x → j < deg x → iter i x ≡ iter j x → i ≡ j
orbit-distinct x {i} {j} i< j< e with ℕP.<-cmp i j
... | tri≈ _ i≡j _ = i≡j
... | tri< i<j _ _ = ⊥-elim (gap-contra i j i<j e j<)
  where
  gap-contra : ∀ a b → a < b → iter a x ≡ iter b x → b < deg x → _
  gap-contra a b a<b e′ b< with gap a b a<b
  ... | k , refl = deg-minimal x (suc k) (s≤s z≤n) (ℕP.≤-trans (s≤s (ℕP.m≤n+m (suc k) a)) b<)
                     (sym (iter-injective a (trans e′ (iter-+ a (suc k) x))))
... | tri> _ _ j<i with gap j i j<i
...   | k , refl = ⊥-elim (deg-minimal x (suc k) (s≤s z≤n)
                     (ℕP.≤-trans (s≤s (ℕP.m≤n+m (suc k) j)) i<)
                     (sym (iter-injective j (trans (sym e) (iter-+ j (suc k) x)))))

------------------------------------------------------------------------
-- Orbit representatives

Rep : Fin m → Set
Rep x = ∀ (j : Fin (deg x)) → toℕ x ≤ toℕ (iter (toℕ j) x)

rep? : ∀ x → Dec (Rep x)
rep? x = FP.all? (λ j → toℕ x ℕP.≤? toℕ (iter (toℕ j) x))

-- A representative is below every point of its orbit.
rep-all : ∀ {y} → Rep y → ∀ t → toℕ y ≤ toℕ (iter t y)
rep-all {y} r t =
  subst (λ z → toℕ y ≤ toℕ z)
        (trans (cong (λ u → iter u y) (FP.toℕ-fromℕ< (m%n<n t (deg y)))) (sym (periodic y t)))
        (r (fromℕ< (m%n<n t (deg y))))

private
  argmin : ∀ {k} (f : Fin (suc k) → ℕ) → Σ (Fin (suc k)) λ i → ∀ j → f i ≤ f j
  argmin {zero} f = fz , λ { fz → ℕP.≤-refl }
  argmin {suc k} f with argmin (f ∘ fs)
  ... | i , p with f fz ℕP.≤? f (fs i)
  ...   | yes h = fz , λ { fz → ℕP.≤-refl ; (fs j) → ℕP.≤-trans h (p j) }
  ...   | no ¬h = fs i , λ { fz → ℕP.<⇒≤ (ℕP.≰⇒> ¬h) ; (fs j) → p j }

-- Indicator of a decidable proposition.
ι : ∀ {a} {A : Set a} → Dec A → ℕ
ι (yes _) = 1
ι (no  _) = 0

private
  sum-zero : ∀ {n} (f : Fin n → ℕ) → (∀ i → f i ≡ 0) → sum f ≡ 0
  sum-zero {zero}  f z = refl
  sum-zero {suc n} f z = cong₂ _+_ (z fz) (sum-zero (f ∘ fs) (z ∘ fs))

  sum-unique : ∀ {n} {P : Fin n → Set} (P? : ∀ i → Dec (P i)) i₀ → P i₀ → (∀ i → i ≢ i₀ → ¬ P i) →
               sum (λ i → ι (P? i)) ≡ 1
  sum-unique {suc n} P? fz p no-other with P? fz
  ... | no ¬p = contradiction p ¬p
  ... | yes _ = cong suc (sum-zero _ λ i → ι-no (P? (fs i)) (no-other (fs i) λ ()))
    where
    ι-no : ∀ {A : Set} (d : Dec A) → ¬ A → ι d ≡ 0
    ι-no (yes a) ¬a = contradiction a ¬a
    ι-no (no _)  _  = refl
  sum-unique {suc n} P? (fs i₀) p no-other with P? fz
  ... | yes q = contradiction q (no-other fz λ ())
  ... | no _  = sum-unique (P? ∘ fs) i₀ p λ i i≢ → no-other (fs i) (i≢ ∘ FP.suc-injective)

  sum-const : ∀ n c → sum {n} (λ _ → c) ≡ n * c
  sum-const zero    c = refl
  sum-const (suc n) c = cong (c +_) (sum-const n c)

-- Each orbit has exactly one representative.
rep-unique : ∀ x → sum {deg x} (λ i → ι (rep? (iter (toℕ i) x))) ≡ 1
rep-unique x = sum-unique (λ i → rep? (iter (toℕ i) x)) i₀ rep₀ others
  where
  d = deg x
  pos : ℕ → ℕ
  pos t = toℕ (iter t x)
  i₀ = proj₁ (argmin {proj₁ (minimal x)} (pos ∘ toℕ))
  low : ∀ (j : Fin d) → pos (toℕ i₀) ≤ pos (toℕ j)
  low = proj₂ (argmin {proj₁ (minimal x)} (pos ∘ toℕ))
  -- every point of the orbit is at or above σ^i₀ x
  low-all : ∀ t → pos (toℕ i₀) ≤ pos t
  low-all t = subst (λ z → pos (toℕ i₀) ≤ toℕ z)
    (trans (cong (λ u → iter u x) (FP.toℕ-fromℕ< (m%n<n t d))) (sym (periodic x t)))
    (low (fromℕ< (m%n<n t d)))
  rep₀ : Rep (iter (toℕ i₀) x)
  rep₀ j = subst (λ z → pos (toℕ i₀) ≤ toℕ z) (iter-+ (toℕ j) (toℕ i₀) x)
                 (low-all (toℕ j + toℕ i₀))
  others : ∀ i → i ≢ i₀ → ¬ Rep (iter (toℕ i) x)
  others i i≢ r = i≢ (FP.toℕ-injective (orbit-distinct x (FP.toℕ<n i) (FP.toℕ<n i₀) same))
    where
    back : iter (toℕ i₀ + (d ∸ toℕ i)) (iter (toℕ i) x) ≡ iter (toℕ i₀) x
    back = trans (sym (iter-+ (toℕ i₀ + (d ∸ toℕ i)) (toℕ i) x))
           (trans (cong (λ t → iter t x)
                    (trans (ℕP.+-assoc (toℕ i₀) (d ∸ toℕ i) (toℕ i))
                           (cong (toℕ i₀ +_) (ℕP.m∸n+n≡m (ℕP.<⇒≤ (FP.toℕ<n i))))))
           (trans (iter-+ (toℕ i₀) d x) (cong (iter (toℕ i₀)) (deg-fixed x))))
    le : pos (toℕ i) ≤ pos (toℕ i₀)
    le = subst (λ z → pos (toℕ i) ≤ toℕ z) back (rep-all r (toℕ i₀ + (d ∸ toℕ i)))
    same : iter (toℕ i) x ≡ iter (toℕ i₀) x
    same = FP.toℕ-injective (ℕP.≤-antisym le (low i))

------------------------------------------------------------------------
-- Counts

-- Fixed points of σ^n.
N : ℕ → ℕ
N n = sum (λ x → ι (iter n x FP.≟ x))

-- Points of degree d.
Exact : ℕ → ℕ
Exact d = sum (λ x → ι (deg x ℕP.≟ d))

-- Orbits of size d, i.e. closed points of degree d.
private
  orbitInd : ℕ → Fin m → ℕ
  orbitInd d y = ι (deg y ℕP.≟ d) * ι (rep? y)

B : ℕ → ℕ
B d = sum (orbitInd d)

exact-count : ∀ n → Exact n ≡ n * B n
exact-count n = trans step₁ (trans step₂ (trans step₃ (sum-const n (B n))))
  where
  ι-deg : ∀ {a b} → a ≡ b → ι (a ℕP.≟ n) ≡ ι (b ℕP.≟ n)
  ι-deg refl = refl
  F : Fin m → Fin n → ℕ
  F x i = ι (deg x ℕP.≟ n) * ι (rep? (iter (toℕ i) x))
  per-point : ∀ x → ι (deg x ℕP.≟ n) ≡ sum {n} (F x)
  per-point x with deg x ℕP.≟ n
  ... | yes refl = sym (trans (sum-cong-≗ {deg x} {λ i → 1 * ι (rep? (iter (toℕ i) x))}
                                   {λ i → ι (rep? (iter (toℕ i) x))} (λ i → ℕP.+-identityʳ _))
                              (rep-unique x))
  ... | no _     = sym (sum-zero {n} (λ i → 0 * ι (rep? (iter (toℕ i) x))) λ _ → refl)
  shift : ∀ k → sum (λ x → orbitInd n (iter k x)) ≡ B n
  shift k = sym (trans (sum-permute (orbitInd n) (power k))
                       (sum-cong-≗ λ x → cong (orbitInd n) (power-apply k x)))
  step₁ : Exact n ≡ sum {m} (λ x → sum {n} (F x))
  step₁ = sum-cong-≗ per-point
  step₂ : sum {m} (λ x → sum {n} (F x)) ≡ sum {n} (λ i → sum {m} (λ x → F x i))
  step₂ = ∑-comm F
  inner : ∀ (i : Fin n) → sum {m} (λ x → F x i) ≡ B n
  inner i = trans (sum-cong-≗ {m} {λ x → F x i} {λ x → orbitInd n (iter (toℕ i) x)}
                    (λ x → cong (_* ι (rep? (iter (toℕ i) x))) (sym (ι-deg (deg-iter (toℕ i) x)))))
                  (shift (toℕ i))
  step₃ : sum {n} (λ i → sum {m} (λ x → F x i)) ≡ sum {n} (λ _ → B n)
  step₃ = sum-cong-≗ inner

exact-divisible : ∀ n → n ∣ Exact n
exact-divisible n = divides (B n) (trans (exact-count n) (ℕP.*-comm n (B n)))

private
  Σ≤-sum : ∀ k (h : Fin m → ℕ → ℕ) → sum (λ x → Σ≤ k (h x)) ≡ Σ≤ k (λ d → sum (λ x → h x d))
  Σ≤-sum zero    h = sum-zero {m} (λ x → Σ≤ zero (h x)) λ _ → refl
  Σ≤-sum (suc k) h = trans (∑-distrib-+ (λ x → Σ≤ k (h x)) (λ x → h x (suc k)))
                           (cong (_+ sum (λ x → h x (suc k))) (Σ≤-sum k h))

  restrict-sum : ∀ n (g : Fin m → ℕ → ℕ) d →
                 sum (λ x → restrict n (g x) d) ≡ restrict n (λ e → sum (λ x → g x e)) d
  restrict-sum n g d = help (d Data.Nat.Divisibility.∣? n)
    where
    help : Dec (d ∣ n) → sum (λ x → restrict n (g x) d) ≡ restrict n (λ e → sum (λ x → g x e)) d
    help (yes d∣) = trans (sum-cong-≗ λ x → restrict-yes n (g x) d∣) (sym (restrict-yes n _ d∣))
    help (no ¬d)  = trans (sum-zero _ λ x → restrict-no n (g x) ¬d) (sym (restrict-no n _ ¬d))

  -- For n ≥ 1, σ^n fixes x exactly when deg x is one of the divisors of n.
  fixed-point : ∀ k x → ι (iter (suc k) x FP.≟ x) ≡ divisorSum (suc k) (λ d → ι (deg x ℕP.≟ d))
  fixed-point k x with iter (suc k) x FP.≟ x
  ... | yes f = sym (trans (Σ≤-point (suc k) (deg x) (s≤s z≤n) (∣⇒≤ (fixed⇒deg∣ f))
                             λ d d≢ → restrict-zero d (ι-ne d≢))
                     (trans (restrict-yes (suc k) _ (fixed⇒deg∣ f)) (ι-self (deg x))))
    where
    ι-self : ∀ a → ι (a ℕP.≟ a) ≡ 1
    ι-self a with a ℕP.≟ a
    ... | yes _ = refl
    ... | no ¬a = contradiction refl ¬a
    ι-ne : ∀ {d} → d ≢ deg x → ι (deg x ℕP.≟ d) ≡ 0
    ι-ne {d} d≢ with deg x ℕP.≟ d
    ... | yes e = contradiction (sym e) d≢
    ... | no _  = refl
    restrict-zero : ∀ d → ι (deg x ℕP.≟ d) ≡ 0 → restrict (suc k) (λ d → ι (deg x ℕP.≟ d)) d ≡ 0
    restrict-zero d z = trans (restrict-cong (suc k) d z) (restrict-0 d)
      where
      restrict-0 : ∀ d → restrict (suc k) (λ _ → 0) d ≡ 0
      restrict-0 d with d Data.Nat.Divisibility.∣? suc k
      ... | yes _ = refl
      ... | no _  = refl
  ... | no ¬f = sym (Σ≤-zero (suc k) λ d _ _ → term d)
    where
    term : ∀ d → restrict (suc k) (λ d → ι (deg x ℕP.≟ d)) d ≡ 0
    term d = help (d Data.Nat.Divisibility.∣? suc k)
      where
      help : Dec (d ∣ suc k) → restrict (suc k) (λ d → ι (deg x ℕP.≟ d)) d ≡ 0
      help (no ¬d) = restrict-no (suc k) _ ¬d
      help (yes d∣) = trans (restrict-yes (suc k) _ d∣) (ι-0 (deg x ℕP.≟ d))
        where
        ι-0 : (e : Dec (deg x ≡ d)) → ι e ≡ 0
        ι-0 (yes refl) = contradiction (deg∣⇒fixed d∣) ¬f
        ι-0 (no _)     = refl

-- The number of fixed points of σ^n is the number of points of degree
-- dividing n.
fixed-count-exact : ∀ n → 1 ≤ n → N n ≡ divisorSum n Exact
fixed-count-exact (suc k) _ =
  trans (sum-cong-≗ (fixed-point k))
  (trans (Σ≤-sum (suc k) (λ x → restrict (suc k) (λ d → ι (deg x ℕP.≟ d))))
         (Σ≤-cong (suc k) λ d _ _ → restrict-sum (suc k) (λ x d → ι (deg x ℕP.≟ d)) d))

-- N n = Σ_{d∣n} d · B d.
fixed-count : ∀ n → 1 ≤ n → N n ≡ divisorSum n (λ d → d * B d)
fixed-count n 1≤n = trans (fixed-count-exact n 1≤n)
  (Σ≤-cong n λ d _ _ → restrict-cong n d (exact-count d))

-- The closed-point counts are recovered from the fixed-point counts.
recover-orbits : ∀ n → 1 ≤ n → recover N n ≡ B n
recover-orbits = recover-correct N B fixed-count

primitive-divisible : ∀ k → suc k ∣ N (suc k) ∸ properSum (suc k) (λ d → d * B d)
primitive-divisible k = divides (B (suc k))
  (trans (primitive-count N B fixed-count k) (ℕP.*-comm (suc k) (B (suc k))))
