{-# OPTIONS --safe --without-K #-}
-- Euler's identity Σ_{d∣n} φ(d) = n for n ≥ 1, where φ(d) = #{k < d : gcd(k, d) = 1}.
--
-- Proof by a fibre count. For k < n the value gcd(k, n) divides n, so exactly one d ≤ n
-- satisfies d · gcd(k, n) = n (`fibre-one`). Hence
--     n = Σ_{k<n} 1 = Σ_{d≤n} #{k < n : d · gcd(k, n) = n}.
-- If d ∤ n the inner count is 0 (`count-divisor`). If n = c·d with c ≥ 1, then d · gcd(k, n) = n
-- says gcd(k, n) = c, which forces c ∣ k. Writing k = c·j + r with r < c, only r = 0 survives
-- (`block`, `sumTo-head`), and gcd(c·j, c·d) = c·gcd(j, d). So the inner count is
-- #{j < d : gcd(j, d) = 1} = φ(d).
--
-- Reference: G. H. Hardy and E. M. Wright, An Introduction to the Theory of Numbers, 6th ed., §5.5
-- (Σ_{d∣n} φ(d) = n). Mathlib has the same identity as `Nat.sum_totient`; this proof is a separate
-- fibre argument without division.
module NumberTheory.TotientDivisorSum where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; s≤s; z≤n; NonZero; ≢-nonZero)
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility using (_∣_; divides; _∣?_; n∣n; ∣m+n∣m⇒∣n; ∣-trans; ∣⇒≤)
open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd[m,n]≢0; c*gcd[m,n]≡gcd[cm,cn])
open import Data.Bool.Base using (Bool; true; false)
open import Data.Sum.Base using (inj₂)
open import Relation.Nullary using (Dec; yes; no; ¬_; contradiction)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)
open ℕP using (_≟_)

------------------------------------------------------------------------
-- Finite sums over [0, n) and indicators of decidable predicates.

ind : Bool → ℕ
ind true = 1
ind false = 0

-- Σ_{k<n} f k
sumTo : (ℕ → ℕ) → ℕ → ℕ
sumTo f zero = 0
sumTo f (suc n) = sumTo f n + f n

-- φ(d) = #{k < d : gcd(k, d) = 1}
φ : ℕ → ℕ
φ d = sumTo (λ k → ind (does (gcd k d ≟ 1))) d

ind-yes : ∀ {P : Set} (P? : Dec P) → P → ind (does P?) ≡ 1
ind-yes (yes _) _ = refl
ind-yes (no ¬p) p = contradiction p ¬p

ind-no : ∀ {P : Set} (P? : Dec P) → ¬ P → ind (does P?) ≡ 0
ind-no (yes p) ¬p = contradiction p ¬p
ind-no (no _) _ = refl

-- Predicates with the same extension have equal indicators.
ind-iff : ∀ {P Q : Set} (P? : Dec P) (Q? : Dec Q) → (P → Q) → (Q → P) → ind (does P?) ≡ ind (does Q?)
ind-iff (yes _) (yes _) _ _ = refl
ind-iff (yes p) (no ¬q) p→q _ = contradiction (p→q p) ¬q
ind-iff (no ¬p) (yes q) _ q→p = contradiction (q→p q) ¬p
ind-iff (no _) (no _) _ _ = refl

sumTo-cong : ∀ {f g : ℕ → ℕ} n → (∀ k → k < n → f k ≡ g k) → sumTo f n ≡ sumTo g n
sumTo-cong zero _ = refl
sumTo-cong {f} {g} (suc n) eq =
  cong₂ _+_ (sumTo-cong n (λ k k<n → eq k (ℕP.≤-trans k<n (ℕP.n≤1+n n)))) (eq n (s≤s ℕP.≤-refl))

sumTo-zero : ∀ {f : ℕ → ℕ} n → (∀ k → k < n → f k ≡ 0) → sumTo f n ≡ 0
sumTo-zero zero _ = refl
sumTo-zero {f} (suc n) eq =
  cong₂ _+_ (sumTo-zero n (λ k k<n → eq k (ℕP.≤-trans k<n (ℕP.n≤1+n n)))) (eq n (s≤s ℕP.≤-refl))

sumTo-const : ∀ n → sumTo (λ _ → 1) n ≡ n
sumTo-const zero = refl
sumTo-const (suc n) = trans (cong (_+ 1) (sumTo-const n)) (ℕP.+-comm n 1)

sumTo-+ : ∀ f g n → sumTo (λ k → f k + g k) n ≡ sumTo f n + sumTo g n
sumTo-+ f g zero = refl
sumTo-+ f g (suc n) = trans (cong₂ _+_ (sumTo-+ f g n) refl)
  (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl (sumTo f n) (sumTo g n) (f n) (g n))

sumTo-split : ∀ f a b → sumTo f (a + b) ≡ sumTo f a + sumTo (λ r → f (a + r)) b
sumTo-split f a zero = trans (cong (sumTo f) (ℕP.+-identityʳ a)) (sym (ℕP.+-identityʳ (sumTo f a)))
sumTo-split f a (suc b) = trans (cong (sumTo f) (ℕP.+-suc a b))
  (trans (cong (λ x → x + f (a + b)) (sumTo-split f a b))
  (solve 3 (λ x y z → (x :+ y) :+ z := x :+ (y :+ z)) refl (sumTo f a) (sumTo (λ r → f (a + r)) b) (f (a + b))))

sumTo-swap : ∀ (F : ℕ → ℕ → ℕ) N T →
  sumTo (λ k → sumTo (F k) T) N ≡ sumTo (λ t → sumTo (λ k → F k t) N) T
sumTo-swap F zero T = sym (sumTo-zero T (λ t _ → refl))
sumTo-swap F (suc N) T = trans (cong (λ x → x + sumTo (F N) T) (sumTo-swap F N T))
  (sym (sumTo-+ (λ t → sumTo (λ k → F k t) N) (F N) T))

-- Σ_{r≤m} h r = h 0 when h vanishes at 0 < r ≤ m.
sumTo-head : ∀ h m → (∀ r → 0 < r → r ≤ m → h r ≡ 0) → sumTo h (suc m) ≡ h 0
sumTo-head h zero _ = ℕP.+-identityˡ (h 0)
sumTo-head h (suc m) van =
  trans (cong (λ x → x + h (suc m)) (sumTo-head h m (λ r p q → van r p (ℕP.≤-trans q (ℕP.n≤1+n m)))))
        (trans (cong (λ x → h 0 + x) (van (suc m) (s≤s z≤n) ℕP.≤-refl)) (ℕP.+-identityʳ (h 0)))

-- Blocks of length c: Σ_{k<c·d} G k = Σ_{j<d} Σ_{r<c} G (c·j + r).
block : ∀ G c d → sumTo G (c * d) ≡ sumTo (λ j → sumTo (λ r → G (c * j + r)) c) d
block G c zero = cong (sumTo G) (ℕP.*-zeroʳ c)
block G c (suc d) = trans (cong (sumTo G) (trans (ℕP.*-suc c d) (ℕP.+-comm c (c * d))))
  (trans (sumTo-split G (c * d) c)
    (cong (λ x → x + sumTo (λ r → G (c * d + r)) c) (block G c d)))

-- The indicator of exactly one t, at a point v below T, sums to 1.
one-hot : ∀ (P : ℕ → Set) (P? : ∀ t → Dec (P t)) (v T : ℕ) →
  (∀ t → P t → t ≡ v) → P v → v < T → sumTo (λ t → ind (does (P? t))) T ≡ 1
one-hot P P? v zero _ _ ()
one-hot P P? v (suc T) uniq Pv v<T with v ≟ T
... | yes v≡T = cong₂ _+_ (sumTo-zero T (λ t t<T → ind-no (P? t) (λ Pt → contradiction
                    (trans (uniq t Pt) v≡T) (ℕP.<⇒≢ t<T)))) (ind-yes (P? T) (subst P v≡T Pv))
... | no v≢T = trans (cong₂ _+_ (one-hot P P? v T uniq Pv (ℕP.≤∧≢⇒< (ℕP.≤-pred v<T) v≢T))
                       (ind-no (P? T) (λ PT → v≢T (sym (uniq T PT)))))
                     refl

------------------------------------------------------------------------
-- Fibres of k ↦ gcd(k, n).

-- For n ≥ 1 and every k, exactly one d ≤ n satisfies d · gcd(k, n) = n.
fibre-one : ∀ n k → 0 < n → sumTo (λ d → ind (does (d * gcd k n ≟ n))) (suc n) ≡ 1
fibre-one n k n>0 = one-hot (λ d → d * g ≡ n) (λ d → d * g ≟ n) e (suc n) uniq (sym eq) e<sn
  where
  g = gcd k n
  n≢0 : n ≢ 0
  n≢0 eq = ℕP.<⇒≢ n>0 (sym eq)
  g≢0 : g ≢ 0
  g≢0 = gcd[m,n]≢0 k n (inj₂ n≢0)
  open _∣_ (gcd[m,n]∣n k n) renaming (quotient to e; equality to eq)
  uniq : ∀ t → t * g ≡ n → t ≡ e
  uniq t h = ℕP.*-cancelʳ-≡ t e g {{≢-nonZero g≢0}} (trans h eq)
  e≤n : e ≤ n
  e≤n = subst (e ≤_) (sym eq) (ℕP.m≤m*n e g {{≢-nonZero g≢0}})
  e<sn : e < suc n
  e<sn = s≤s e≤n

------------------------------------------------------------------------
-- The inner count for d ∣ n, n = c·d with c = suc c'.

-- For j < d, the sum over r < c keeps only r = 0, where the term is 1 exactly when gcd(j, d) = 1.
inner : ∀ c' d j → j < d →
  sumTo (λ r → ind (does (d * gcd (suc c' * j + r) (suc c' * d) ≟ suc c' * d))) (suc c')
    ≡ ind (does (gcd j d ≟ 1))
inner c' d j j<d = trans (sumTo-head h c' van) (ind-iff P0 (gcd j d ≟ 1) fwd bwd)
  where
  c = suc c'
  c≢0 : c ≢ 0
  c≢0 ()
  h : ℕ → ℕ
  h r = ind (does (d * gcd (c * j + r) (c * d) ≟ c * d))
  d>0 : 0 < d
  d>0 = ℕP.≤-trans (s≤s z≤n) j<d
  d≢0 : d ≢ 0
  d≢0 eq = ℕP.<⇒≢ d>0 (sym eq)
  P0 : Dec (d * gcd (c * j + 0) (c * d) ≡ c * d)
  P0 = d * gcd (c * j + 0) (c * d) ≟ c * d
  -- gcd(c·j, c·d) = c · gcd(j, d)
  Gx : gcd (c * j + 0) (c * d) ≡ c * gcd j d
  Gx = trans (cong (λ x → gcd x (c * d)) (ℕP.+-identityʳ (c * j))) (sym (c*gcd[m,n]≡gcd[cm,cn] c j d))
  fwd : d * gcd (c * j + 0) (c * d) ≡ c * d → gcd j d ≡ 1
  fwd eq = ℕP.*-cancelˡ-≡ (gcd j d) 1 d {{≢-nonZero d≢0}} eq4
    where
    eq1 : d * (c * gcd j d) ≡ c * d
    eq1 = trans (sym (cong (d *_) Gx)) eq
    eq2 : c * (d * gcd j d) ≡ c * (d * 1)
    eq2 = trans (solve 3 (λ c d g → c :* (d :* g) := d :* (c :* g)) refl c d (gcd j d))
            (trans eq1 (sym (cong (c *_) (ℕP.*-identityʳ d))))
    eq3 : d * gcd j d ≡ d * 1
    eq3 = ℕP.*-cancelˡ-≡ (d * gcd j d) (d * 1) c {{≢-nonZero c≢0}} eq2
    eq4 : d * gcd j d ≡ d * 1
    eq4 = eq3
  bwd : gcd j d ≡ 1 → d * gcd (c * j + 0) (c * d) ≡ c * d
  bwd g≡1 = trans (cong (d *_) Gx) (trans (cong (λ x → d * (c * x)) g≡1)
              (trans (cong (d *_) (ℕP.*-identityʳ c)) (ℕP.*-comm d c)))
  notP : ∀ r → 0 < r → r ≤ c' → ¬ (d * gcd (c * j + r) (c * d) ≡ c * d)
  notP r r>0 r≤c' eq = ℕP.1+n≰n (ℕP.≤-trans cle r≤c')
    where
    s1 : gcd (c * j + r) (c * d) ≡ c
    s1 = ℕP.*-cancelˡ-≡ (gcd (c * j + r) (c * d)) c d {{≢-nonZero d≢0}} (trans eq (ℕP.*-comm c d))
    cdiv : c ∣ gcd (c * j + r) (c * d)
    cdiv = divides 1 (trans s1 (sym (ℕP.*-identityˡ c)))
    cdiv2 : c ∣ (c * j + r)
    cdiv2 = ∣-trans cdiv (gcd[m,n]∣m (c * j + r) (c * d))
    cr : c ∣ r
    cr = ∣m+n∣m⇒∣n cdiv2 (divides j (ℕP.*-comm c j))
    r≢0 : r ≢ 0
    r≢0 eq0 = ℕP.<⇒≢ r>0 (sym eq0)
    cle : c ≤ r
    cle = ∣⇒≤ {{≢-nonZero r≢0}} cr
  van : ∀ r → 0 < r → r ≤ c' → h r ≡ 0
  van r r>0 r≤c' = ind-no (d * gcd (c * j + r) (c * d) ≟ c * d) (notP r r>0 r≤c')

-- Σ_{j<d} Σ_{r<c} = φ(d) for the block decomposition of Σ_{k < c·d}.
count-core : ∀ c' d → sumTo (λ k → ind (does (d * gcd k (suc c' * d) ≟ suc c' * d))) (suc c' * d) ≡ φ d
count-core c' d = trans (block (λ k → ind (does (d * gcd k (suc c' * d) ≟ suc c' * d))) (suc c') d)
  (sumTo-cong d (λ j j<d → inner c' d j j<d))

------------------------------------------------------------------------
-- Euler's identity.

-- The inner count for a given d: 0 when d ∤ n, and φ(d) when d ∣ n.
core-n : ∀ n d q → 0 < n → n ≡ q * d →
  sumTo (λ k → ind (does (d * gcd k n ≟ n))) n ≡ φ d
core-n n d zero n>0 eq = contradiction (sym eq) (ℕP.<⇒≢ n>0)
core-n n d (suc c') n>0 eq = subst (λ x → sumTo (λ k → ind (does (d * gcd k x ≟ x))) x ≡ φ d)
  (sym eq) (count-core c' d)

-- Case split on a decidable proposition P: L ≡ ind(P?) · f, given the two cases.
dispatch : ∀ {P : Set} (P? : Dec P) (L f : ℕ) → (P → L ≡ f) → (¬ P → L ≡ 0) → L ≡ ind (does P?) * f
dispatch (yes p) L f y _ = trans (y p) (sym (ℕP.*-identityˡ f))
dispatch (no ¬p) L f _ n = n ¬p

count-divisor : ∀ n d → 0 < n →
  sumTo (λ k → ind (does (d * gcd k n ≟ n))) n ≡ ind (does (d ∣? n)) * φ d
count-divisor n d n>0 = dispatch (d ∣? n) (sumTo (λ k → ind (does (d * gcd k n ≟ n))) n) (φ d) yes-br no-br
  where
  yes-br : d ∣ n → sumTo (λ k → ind (does (d * gcd k n ≟ n))) n ≡ φ d
  yes-br (divides q eq) = core-n n d q n>0 eq
  no-br : ¬ (d ∣ n) → sumTo (λ k → ind (does (d * gcd k n ≟ n))) n ≡ 0
  no-br d∤n = sumTo-zero n (λ k _ → ind-no (d * gcd k n ≟ n)
    (λ eq → d∤n (divides (gcd k n) (trans (sym eq) (ℕP.*-comm d (gcd k n))))))

divisor-sum : ∀ n → 0 < n → sumTo (λ d → ind (does (d ∣? n)) * φ d) (suc n) ≡ n
divisor-sum n n>0 = sym (trans (sym (sumTo-const n))
  (trans (sumTo-cong n (λ k _ → sym (fibre-one n k n>0)))
  (trans (sumTo-swap (λ k d → ind (does (d * gcd k n ≟ n))) n (suc n))
         (sumTo-cong (suc n) (λ d _ → count-divisor n d n>0)))))
