{-# OPTIONS --safe --without-K #-}
-- The number of solutions of x^m = 1 in the unit group of a finite field.
--
-- Let U be the list of nonzero elements of a field with |U| = N. Then
--   #{x ∈ U : x^m = 1} = gcd(m, N)                                   (`count-power`).
-- Proof. An element x of order d satisfies x^m = 1 exactly when d ∣ m (`pow-divides` and
-- `pow-dvd`). Summing over d gives #{x : x^m = 1} = Σ_{d ≤ N} #{x : ord x = d} [d ∣ m]. The
-- counts #{x : ord x = d} are at most φ(d) when d ∣ N and zero otherwise (`count-le`). Their total
-- is N, and Σ_{d ∣ N} φ(d) = N (`divisor-sum`). Since the two sums agree, every term agrees
-- (`squeeze`), so #{x : ord x = d} = φ(d) for d ∣ N. Then Σ_{d ∣ N, d ∣ m} φ(d) = gcd(m, N)
-- by `divisor-sum` applied to gcd(m, N).
--
-- References: this is the counting step of the proof that the number of solutions of x^m = 1 in
-- F_q^× is gcd(m, q − 1) (Lidl–Niederreiter, Finite Fields, 2nd ed., 1997, Ch. 2; section number
-- not checked). The argument here is an in-house proof via the squeeze above.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (does)
open import Relation.Nullary.Decidable.Core using (_×?_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_; z≤n; s≤s; NonZero; ≢-nonZero)
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility using (_∣_; _∣?_; ∣⇒≤; ∣-trans)
open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd[m,n]≢0; gcd-greatest)
open import Data.List.Base using (List; _∷_; []; length)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import NumberTheory.TotientDivisorSum using (ind; sumTo; φ; sumTo-cong; sumTo-zero; one-hot; divisor-sum; ind-yes; ind-no)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:*_; _:=_)

module LinearAlgebra.FiniteFieldPowerCount {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField }) using (semiring)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-homo-*)

open import LinearAlgebra.FiniteFieldUnits isField _≟_ inverse nontrivial
open import LinearAlgebra.FiniteFieldOrder isField _≟_ inverse nontrivial
open import LinearAlgebra.FiniteFieldCyclic isField _≟_ inverse nontrivial

------------------------------------------------------------------------
-- Indicators and sums.

-- The product of two indicators is the indicator of the conjunction.
ind-∧ : ∀ {P Q R : Set} (P? : Dec P) (Q? : Dec Q) (R? : Dec R) →
  (R → P) → (R → Q) → (P → Q → R) → ind (does P?) * ind (does Q?) ≡ ind (does R?)
ind-∧ (yes p) (yes q) (yes r) _ _ _ = refl
ind-∧ (yes p) (yes q) (no ¬r) _ _ h = ⊥-elim (¬r (h p q))
ind-∧ (yes p) (no ¬q) (yes r) _ hq _ = ⊥-elim (¬q (hq r))
ind-∧ (yes p) (no ¬q) (no ¬r) _ _ _ = refl
ind-∧ (no ¬p) Q? R? hp _ _ = sym (ind-no R? (λ r → ¬p (hp r)))

sumL-mul : ∀ (f : A → ℕ) (c : ℕ) (L : List A) → sumL (λ x → f x * c) L ≡ sumL f L * c
sumL-mul f c [] = refl
sumL-mul f c (x ∷ L) = trans (cong (f x * c +_) (sumL-mul f c L)) (sym (ℕP.*-distribʳ-+ c (f x) (sumL f L)))

-- If f ≤ g pointwise and the sums up to T agree, then f = g below T.
squeeze : ∀ (f g : ℕ → ℕ) (T : ℕ) → (∀ d → f d ≤ g d) → sumTo f T ≡ sumTo g T →
  ∀ d → d < T → f d ≡ g d
squeeze f g T le eq d d<T with ℕP._≟_ (f d) (g d)
... | yes fd≡gd = fd≡gd
... | no fd≢gd = ⊥-elim (ℕP.<⇒≢ (sumTo-strict {f} {g} T d (λ e _ → le e) d<T (ℕP.≤∧≢⇒< (le d) fd≢gd)) eq)

-- A sum over [0, g + j) equals the sum over [0, g) when f vanishes on [g, ∞).
sumTo-tail : ∀ (f : ℕ → ℕ) (g j : ℕ) → (∀ d → g ≤ d → f d ≡ 0) → sumTo f (g + j) ≡ sumTo f g
sumTo-tail f g zero h = cong (sumTo f) (ℕP.+-identityʳ g)
sumTo-tail f g (suc j) h = trans (cong (sumTo f) (ℕP.+-suc g j))
  (trans (cong₂ _+_ (sumTo-tail f g j h) (h (g + j) (ℕP.m≤m+n g j))) (ℕP.+-identityʳ (sumTo f g)))

------------------------------------------------------------------------
-- Orders and powers.

-- If x has order d and d ∣ m, then x^m = 1.
pow-dvd : ∀ {x d m} → Ord x d → d ∣ m → x ^ m ≡ 𝟙
pow-dvd {x} {d} {m} (_ , xd , _) dm = trans (cong (x ^_) (trans eqm (ℕP.*-comm q d))) (pow-mult {x} {d} xd q)
  where
  open _∣_ dm renaming (quotient to q; equality to eqm)

-- For a nonzero x of U: Σ_{d ≤ N} [ord x = d][d ∣ m] = [x^m = 1].
per-pow : ∀ {U} → UnitList U → ∀ {x} → x ≢ 𝟘 → ∀ m →
  sumTo (λ d → ind (does (ord? x d)) * ind (does (d ∣? m))) (suc (length U)) ≡ ind (does ((x ^ m) ≟ 𝟙))
per-pow {U} units {x} x≢0 m = trans (sumTo-cong (suc (length U)) (λ d _ → ind-∧ (ord? x d) (d ∣? m) (R? d) proj₁ proj₂ _,_))
  (go ((x ^ m) ≟ 𝟙))
  where
  R? : ∀ d → Dec (Ord x d × (d ∣ m))
  R? d = ord? x d ×? (d ∣? m)
  go : ∀ (b : Dec (x ^ m ≡ 𝟙)) → sumTo (λ d → ind (does (R? d))) (suc (length U)) ≡ ind (does b)
  go (yes xm) = one-hot (λ t → Ord x t × (t ∣ m)) R? v (suc (length U)) uniq (ov , vm) v<T
    where
    v : ℕ
    v = proj₁ (ord-count units x≢0)
    v<T : v < suc (length U)
    v<T = proj₁ (proj₂ (ord-count units x≢0))
    ov : Ord x v
    ov = proj₂ (proj₂ (ord-count units x≢0))
    vm : v ∣ m
    vm = pow-divides ov xm
    uniq : ∀ t → Ord x t × (t ∣ m) → t ≡ v
    uniq t (ot , _) = ord-unique ot ov
  go (no ¬xm) = sumTo-zero (suc (length U)) (λ d _ → ind-no (R? d) (λ { (od , dm) → ¬xm (pow-dvd od dm) }))

------------------------------------------------------------------------
-- Counting.

-- #{x : ord x = d} = φ(d) for d ≤ N with d ∣ N, and 0 otherwise (`squeeze`).
count-eq : ∀ {U} → UnitList U → ∀ d → d < suc (length U) →
  countL d U ≡ ind (does (d ∣? length U)) * φ d
count-eq {U} units = squeeze (λ d → countL d U) (λ d → ind (does (d ∣? length U)) * φ d) (suc (length U))
  (λ d → count-le units d)
  (trans (total units) (sym (divisor-sum (length U) (nonempty (UnitList.complete units nontrivial)))))

-- Σ_{d ≤ N} ind(d ∣ N) φ(d) [d ∣ m] = gcd(m, N).
gcd-sum : ∀ (m N : ℕ) → 0 < N →
  sumTo (λ d → ind (does (d ∣? N)) * φ d * ind (does (d ∣? m))) (suc N) ≡ gcd m N
gcd-sum m N N>0 = trans (sumTo-cong (suc N) (λ d _ → pointwise d))
  (trans (trans (cong (sumTo F2) (sym eqN)) (sumTo-tail F2 (suc G) (N ∸ G) vanish))
    (divisor-sum G G>0))
  where
  G : ℕ
  G = gcd m N
  N≢0 : N ≢ 0
  N≢0 N≡0 = ℕP.<⇒≢ N>0 (sym N≡0)
  G>0 : 0 < G
  G>0 = pos (gcd[m,n]≢0 m N (inj₂ N≢0))
  G≢0 : G ≢ 0
  G≢0 G≡0 = ℕP.<⇒≢ G>0 (sym G≡0)
  G≤N : G ≤ N
  G≤N = ∣⇒≤ {{≢-nonZero N≢0}} (gcd[m,n]∣n m N)
  F2 : ℕ → ℕ
  F2 d = ind (does (d ∣? G)) * φ d
  pointwise : ∀ d → ind (does (d ∣? N)) * φ d * ind (does (d ∣? m)) ≡ F2 d
  pointwise d = trans (solve 3 (λ a b c → (a :* b) :* c := (a :* c) :* b) refl
                        (ind (does (d ∣? N))) (φ d) (ind (does (d ∣? m))))
                  (cong (_* φ d) (ind-∧ (d ∣? N) (d ∣? m) (d ∣? G)
                    (λ dG → ∣-trans dG (gcd[m,n]∣n m N))
                    (λ dG → ∣-trans dG (gcd[m,n]∣m m N))
                    (λ dN dm → gcd-greatest dm dN)))
  vanish : ∀ d → suc G ≤ d → F2 d ≡ 0
  vanish d Gd = cong (_* φ d) (ind-no (d ∣? G) (λ dG → ℕP.n≮n G (ℕP.≤-trans Gd (∣⇒≤ {{≢-nonZero G≢0}} dG))))
  eqN : suc G + (N ∸ G) ≡ suc N
  eqN = cong suc (ℕP.m+[n∸m]≡n G≤N)

-- Main theorem: #{x ∈ U : x^m = 1} = gcd(m, |U|).
count-power : ∀ {U} → UnitList U → ∀ m → sumL (λ x → ind (does ((x ^ m) ≟ 𝟙))) U ≡ gcd m (length U)
count-power {U} units m = trans e1 (trans (sym (swap-sum F U T)) (trans e2 (trans e3 (gcd-sum m (length U) N>0))))
  where
  T : ℕ
  T = suc (length U)
  N>0 : 0 < length U
  N>0 = nonempty (UnitList.complete units nontrivial)
  F : ℕ → A → ℕ
  F d x = ind (does (ord? x d)) * ind (does (d ∣? m))
  e1 : sumL (λ x → ind (does ((x ^ m) ≟ 𝟙))) U ≡ sumL (λ x → sumTo (λ d → F d x) T) U
  e1 = sumL-cong (All.map (λ {x} x≢0 → sym (per-pow units x≢0 m)) (UnitList.nonzero units))
  e2 : sumTo (λ d → sumL (F d) U) T ≡ sumTo (λ d → countL d U * ind (does (d ∣? m))) T
  e2 = sumTo-cong T (λ d _ → sumL-mul (λ x → ind (does (ord? x d))) (ind (does (d ∣? m))) U)
  e3 : sumTo (λ d → countL d U * ind (does (d ∣? m))) T ≡ sumTo (λ d → ind (does (d ∣? length U)) * φ d * ind (does (d ∣? m))) T
  e3 = sumTo-cong T (λ d d<T → cong (_* ind (does (d ∣? m))) (count-eq units d d<T))
