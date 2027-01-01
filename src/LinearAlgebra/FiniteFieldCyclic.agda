{-# OPTIONS --safe --without-K #-}
-- The multiplicative group of a finite field is cyclic.
--
-- Let U be a unit list of a field K (`UnitList`), N = |U| = |K| − 1.
--
-- * Counting by orders (`total`). For every d, let c_d = #{x ∈ U : ord x = d}. Each x ∈ U has
--   exactly one order v ≤ N, so Σ_{d ≤ N} c_d = N.
-- * Bound (`count-le`). If d ∣ N and some g has order d, then c_d = φ(d) (`count-order`):
--   the d powers g^0, …, g^(d−1) are all the roots of X^d − 1 (`cover`, using `roots-count`),
--   and the power g^k has order d exactly when gcd(k, d) = 1 (`order-pow`). Otherwise c_d ≤ φ(d)
--   trivially (c_d = 0 when d ∤ N or no element has order d). Here φ(d) = #{k < d : gcd(k,d)=1}.
-- * Existence (`exists-order`). Σ_{d | N} φ(d) = N (`divisor-sum`). With c_d ≤ φ(d) on d | N and
--   equal totals, c_N = φ(N) ≥ 1, so some element has order N.
-- * Cyclicity (`cyclic`). If g has order N, every nonzero x equals g^k for some k < N.
--
-- References: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Chapter 2 (F_q^× is
--   cyclic; theorem number not checked); G. H. Hardy and E. M. Wright, An Introduction to the Theory
--   of Numbers, 6th ed., Chapter 5 (Σ_{d∣n} φ(d) = n; section number not checked). The counting
--   argument is an in-house proof, not a transcription of either source.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Binary.Definitions using (DecidableEquality; tri<; tri≈; tri>)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (does)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Decidable.Core using (_×?_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:*_; _:=_)

module LinearAlgebra.FiniteFieldCyclic {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_; z≤n; s≤s; NonZero; ≢-nonZero)
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility using (_∣_; divides; _∣?_; ∣⇒≤; m%n≡0⇒n∣m; n∣n; ∣1⇒≡1)
open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd[m,n]≢0; gcd-greatest; c*gcd[m,n]≡gcd[cm,cn])
open import Data.Nat.Coprimality using (Coprime; coprime-divisor)
open import Data.List.Base using (List; _∷_; []; length; map; allFin)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs as AllPairs
import Data.List.Relation.Unary.Unique.Propositional.Properties as UniqueP
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties as MemberP
import Data.List.Properties as ListP
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as FinP

open import LinearAlgebra.FiniteFieldUnits isField _≟_ inverse nontrivial
open import LinearAlgebra.FiniteFieldOrder isField _≟_ inverse nontrivial
open import LinearAlgebra.FiniteFieldRootCount isField _≟_ inverse nontrivial using (roots-count)
open import LinearAlgebra.FieldIntegral isField inverse using (integral)
open import NumberTheory.TotientDivisorSum
  using (ind; sumTo; φ; sumTo-+; sumTo-cong; sumTo-zero; one-hot; divisor-sum; ind-iff; ind-yes; ind-no)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField })
  using (*-assoc; *-comm; *-identityˡ; *-identityʳ; semiring)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-homo-*; ^-assocʳ)

------------------------------------------------------------------------
-- Sums over lists.

sumL : (A → ℕ) → List A → ℕ
sumL f [] = 0
sumL f (x ∷ L) = f x + sumL f L

sumL-ext : ∀ {f g : A → ℕ} → (∀ x → f x ≡ g x) → ∀ L → sumL f L ≡ sumL g L
sumL-ext h [] = refl
sumL-ext {f} {g} h (x ∷ L) = cong₂ _+_ (h x) (sumL-ext h L)

sumL-cong : ∀ {f g : A → ℕ} {L} → All (λ x → f x ≡ g x) L → sumL f L ≡ sumL g L
sumL-cong All.[] = refl
sumL-cong (eq All.∷ all) = cong₂ _+_ eq (sumL-cong all)

sumL-zero : ∀ {f : A → ℕ} {L} → All (λ x → f x ≡ 0) L → sumL f L ≡ 0
sumL-zero All.[] = refl
sumL-zero (eq All.∷ all) = cong₂ _+_ eq (sumL-zero all)

sumL-one : ∀ L → sumL (λ _ → 1) L ≡ length L
sumL-one [] = refl
sumL-one (x ∷ L) = cong suc (sumL-one L)

-- Exchange of a finite sum over ℕ with a sum over a list.
swap-sum : ∀ (F : ℕ → A → ℕ) (L : List A) (T : ℕ) →
  sumTo (λ d → sumL (F d) L) T ≡ sumL (λ x → sumTo (λ d → F d x) T) L
swap-sum F [] T = sumTo-zero T (λ _ _ → refl)
swap-sum F (x ∷ L) T = trans (sumTo-+ (λ d → F d x) (λ d → sumL (F d) L) T)
  (cong (sumTo (λ d → F d x) T +_) (swap-sum F L T))

-- The number of x ∈ L with order d.
countL : ℕ → List A → ℕ
countL d L = sumL (λ x → ind (does (ord? x d))) L

------------------------------------------------------------------------
-- Monotonicity of finite sums over ℕ.

sumTo-mono : ∀ {f g : ℕ → ℕ} T → (∀ d → d < T → f d ≤ g d) → sumTo f T ≤ sumTo g T
sumTo-mono zero _ = z≤n
sumTo-mono {f} {g} (suc T) h = ℕP.+-mono-≤ (sumTo-mono T (λ d d<T → h d (ℕP.<-trans d<T (ℕP.n<1+n T))))
  (h T (ℕP.n<1+n T))

-- A strict inequality at one index v < T makes the sums strictly ordered.
sumTo-strict : ∀ {f g : ℕ → ℕ} T v → (∀ d → d < T → f d ≤ g d) → v < T → f v < g v →
  sumTo f T < sumTo g T
sumTo-strict {f} {g} (suc T) v h v<sT fv<gv with below-suc v<sT
... | inj₁ v<T = ℕP.+-mono-<-≤ (sumTo-strict T v (λ d d<T → h d (ℕP.<-trans d<T (ℕP.n<1+n T))) v<T fv<gv)
                   (h T (ℕP.n<1+n T))
... | inj₂ refl = ℕP.+-mono-≤-< (sumTo-mono _ (λ d d<T → h d (ℕP.<-trans d<T (ℕP.n<1+n _)))) fv<gv

-- f v is at most the sum of f over [0, T) when v < T.
sumTo-lower : ∀ {f : ℕ → ℕ} T v → v < T → f v ≤ sumTo f T
sumTo-lower {f} (suc T) v v<sT with below-suc v<sT
... | inj₁ v<T = ℕP.≤-trans (sumTo-lower T v v<T) (ℕP.m≤m+n _ _)
... | inj₂ refl = ℕP.m≤n+m _ _

------------------------------------------------------------------------
-- Powers and orders.

pow-nz : ∀ {a} → a ≢ 𝟘 → ∀ k → a ^ k ≢ 𝟘
pow-nz a≢0 zero = nontrivial
pow-nz a≢0 (suc k) = integral a≢0 (pow-nz a≢0 k)

-- g^j = 1 for 0 < j < d contradicts the order d.
ord-min : ∀ {g d} → Ord g d → ∀ j → 0 < j → j < d → g ^ j ≡ 𝟙 → ⊥
ord-min (_ , _ , min) j j>0 j<d gj = ≢0 j>0 (min j j<d gj)

pow-inj-lt : ∀ {g d} → g ≢ 𝟘 → Ord g d → ∀ {k k′} → k < k′ → k′ < d → g ^ k ≡ g ^ k′ → ⊥
pow-inj-lt {g} {d} g≢0 ov {k} {k′} k<k′ k′<d eq = ord-min ov j j>0 j<d gj
  where
  j = k′ ∸ k
  e : k + j ≡ k′
  e = ℕP.m+[n∸m]≡n (ℕP.<⇒≤ k<k′)
  j>0 : 0 < j
  j>0 = ℕP.m<n⇒0<n∸m k<k′
  j<d : j < d
  j<d = ℕP.≤-<-trans (ℕP.m∸n≤m k′ k) k′<d
  eq′ : (g ^ k) ⊗ 𝟙 ≡ (g ^ k) ⊗ (g ^ j)
  eq′ = trans (*-identityʳ (g ^ k)) (trans eq (trans (cong (g ^_) (sym e)) (^-homo-* g k j)))
  gj : g ^ j ≡ 𝟙
  gj = sym (cancel-left (pow-nz g≢0 k) eq′)

-- Distinct exponents below the order give distinct powers.
pow-inj : ∀ {g d} → g ≢ 𝟘 → Ord g d → ∀ {k k′} → k < d → k′ < d → g ^ k ≡ g ^ k′ → k ≡ k′
pow-inj g≢0 ov {k} {k′} k<d k′<d eq with ℕP.<-cmp k k′
... | tri< k<k′ _ _ = ⊥-elim (pow-inj-lt g≢0 ov k<k′ k′<d eq)
... | tri≈ _ k≡k′ _ = k≡k′
... | tri> _ _ k′<k = ⊥-elim (pow-inj-lt g≢0 ov k′<k k<d (sym eq))

pow-fin-inj : ∀ {g d} → g ≢ 𝟘 → Ord g d → {i j : Fin d} → g ^ toℕ i ≡ g ^ toℕ j → i ≡ j
pow-fin-inj g≢0 ov {i} {j} eq = FinP.toℕ-injective (pow-inj g≢0 ov (FinP.toℕ<n i) (FinP.toℕ<n j) eq)

-- (g^k)^d = 1.
pow-root : ∀ {g d} → Ord g d → ∀ k → (g ^ k) ^ d ≡ 𝟙
pow-root {g} {d} (_ , gd , _) k = trans (^-assocʳ g k d)
  (trans (cong (g ^_) (ℕP.*-comm k d)) (pow-mult {g} {d} gd k))

-- Every element of the form ∑ over a decidable bounded search.
any-below : (P : ℕ → Set) → (∀ k → Dec (P k)) → ∀ d → Dec (Σ ℕ (λ k → (k < d) × P k))
any-below P P? zero = no (λ { (_ , () , _) })
any-below P P? (suc d) with any-below P P? d
... | yes (k , k<d , pk) = yes (k , ℕP.<-trans k<d (ℕP.n<1+n d) , pk)
... | no ¬any with P? d
...   | yes pd = yes (d , ℕP.n<1+n d , pd)
...   | no ¬pd = no (anyb-step ¬any ¬pd)
  where
  anyb-step : ∀ {d} {P : ℕ → Set} → ¬ Σ ℕ (λ k → (k < d) × P k) → ¬ P d →
              ¬ Σ ℕ (λ k → (k < suc d) × P k)
  anyb-step ¬any ¬pd (k , k<sd , pk) with below-suc k<sd
  ... | inj₁ k<d = ¬any (k , k<d , pk)
  ... | inj₂ refl = ¬pd pk

allfin-all : ∀ {d} {Q : Fin d → Set} → (∀ i → Q i) → All Q (allFin d)
allfin-all h = AllP.tabulate⁺ h

-- Every x with x^d = 1 is a power of g (Ord g d): the d powers of g are all the roots.
no-root : ∀ {g d} → g ≢ 𝟘 → Ord g d → ∀ x → x ^ d ≡ 𝟙 →
          ¬ Σ ℕ (λ k → (k < d) × (x ≡ g ^ k)) → ⊥
no-root {g} {d} g≢0 ov@(d>0 , gd , _) x xd ¬cov = ℕP.1+n≰n (subst (λ m → suc m ≤ d) len bound)
  where
  P-list = map (λ i → g ^ toℕ i) (allFin d)
  uniqP : Unique P-list
  uniqP = UniqueP.map⁺ (λ {i} {j} eq → pow-fin-inj g≢0 ov eq) (UniqueP.allFin⁺ d)
  x∉P : All (λ y → x ≢ y) P-list
  x∉P = AllP.map⁺ (allfin-all (λ i eq → ¬cov (toℕ i , FinP.toℕ<n i , eq)))
  allP : All (λ y → y ^ d ≡ 𝟙) P-list
  allP = AllP.map⁺ (allfin-all (λ i → pow-root ov (toℕ i)))
  allroot : All (λ y → y ^ d ≡ 𝟙) (x ∷ P-list)
  allroot = xd All.∷ allP
  bound : suc (length P-list) ≤ d
  bound = roots-count d>0 (x ∷ P-list) (x∉P AllPairs.∷ uniqP) allroot
  len : length P-list ≡ d
  len = trans (ListP.length-map (λ i → g ^ toℕ i) (allFin d)) (ListP.length-tabulate (λ i → i))

cover : ∀ {g d} → g ≢ 𝟘 → Ord g d → ∀ x → x ^ d ≡ 𝟙 → Σ ℕ (λ k → (k < d) × (g ^ k ≡ x))
cover {g} {d} g≢0 ov x xd with any-below (λ k → x ≡ g ^ k) (λ k → x ≟ (g ^ k)) d
... | yes (k , k<d , xk) = k , k<d , sym xk
... | no ¬cov = ⊥-elim (no-root g≢0 ov x xd ¬cov)

cover-sum-at : ∀ {g d} → g ≢ 𝟘 → Ord g d → ∀ x → (v : ℕ) → v < d → g ^ v ≡ x →
  sumTo (λ k → ind (does (x ≟ (g ^ k)))) d ≡ 1
cover-sum-at {g} {d} g≢0 ov x v v<d gv =
  trans (sumTo-cong d (λ k k<d → ind-iff (x ≟ (g ^ k)) (P? k) (λ q → k<d , q) proj₂))
        (one-hot Pt P? v d uniq (v<d , sym gv) v<d)
  where
  Pt : ℕ → Set
  Pt t = (t < d) × (x ≡ g ^ t)
  P? : ∀ t → Dec (Pt t)
  P? t = (ℕP._<?_ t d) ×? (x ≟ (g ^ t))
  uniq : ∀ t → Pt t → t ≡ v
  uniq t (t<d , xt) = pow-inj g≢0 ov t<d v<d (trans (sym xt) (sym gv))

-- Σ_{k<d} [x = g^k] = 1 for every x of order d.
cover-sum : ∀ {g d} → g ≢ 𝟘 → Ord g d → ∀ x → x ^ d ≡ 𝟙 →
  sumTo (λ k → ind (does (x ≟ (g ^ k)))) d ≡ 1
cover-sum {g} {d} g≢0 ov x xd with cover g≢0 ov x xd
... | v , v<d , gv = cover-sum-at g≢0 ov x v v<d gv

-- Σ_{k<d} [x = g^k]·[ord x = d] = [ord x = d] for every x.
per-x : ∀ {g d} → g ≢ 𝟘 → Ord g d → ∀ x →
  sumTo (λ k → ind (does (x ≟ (g ^ k))) * ind (does (ord? x d))) d ≡ ind (does (ord? x d))
per-x {g} {d} g≢0 ov x with ord? x d
... | yes ox = trans (sumTo-cong d (λ k _ → trans (cong (ind (does (x ≟ (g ^ k))) *_) (ind-yes (ord? x d) ox))
                                                    (ℕP.*-identityʳ (ind (does (x ≟ (g ^ k)))))))
                 (trans (cover-sum g≢0 ov x (proj₁ (proj₂ ox))) (sym (ind-yes (ord? x d) ox)))
... | no ¬ox = trans (sumTo-zero d (λ k _ → trans (cong (ind (does (x ≟ (g ^ k))) *_) (ind-no (ord? x d) ¬ox))
                                                    (ℕP.*-zeroʳ (ind (does (x ≟ (g ^ k)))))))
                 (sym (ind-no (ord? x d) ¬ox))

-- Multiplicative order of g^k, for an element g of order d.
coprime-dk : ∀ {k d} → gcd k d ≡ 1 → Coprime d k
coprime-dk {k} {d} g1 {c} (cd , ck) = ∣1⇒≡1 (subst (c ∣_) g1 (gcd-greatest ck cd))

-- A power g^e with 0 < e < d, where d ∣ k·e, is not 1 when gcd(k, d) = 1.
minK-core : ∀ {g d k} → Ord g d → gcd k d ≡ 1 → ∀ e → e < d → (g ^ k) ^ e ≡ 𝟙 → e ≢ 0 → ⊥
minK-core {g} {d} {k} ov cop e e<d ke e≢0 = ⊥-elim (ℕP.n≮n d (ℕP.≤-<-trans d≤e e<d))
  where
  dk : d ∣ k * e
  dk = pow-divides {g} {d} {k * e} ov (trans (sym (^-assocʳ g k e)) ke)
  de : d ∣ e
  de = coprime-divisor {m = d} {n = k} {o = e} (coprime-dk cop) dk
  d≤e : d ≤ e
  d≤e = ∣⇒≤ {{≢-nonZero e≢0}} de

ord-pow-bwd : ∀ {g d} → g ≢ 𝟘 → Ord g d → ∀ k → gcd k d ≡ 1 → Ord (g ^ k) d
ord-pow-bwd {g} {d} g≢0 ov@(d>0 , gd , _) k cop = d>0 , pow-root ov k , minK
  where
  minK : (e : ℕ) → e < d → (g ^ k) ^ e ≡ 𝟙 → e ≡ 0
  minK e e<d ke with ℕP._≟_ e 0
  ... | yes e≡0 = e≡0
  ... | no e≢0 = ⊥-elim (minK-core {g} {d} {k} ov cop e e<d ke e≢0)

two≤ : ∀ e → e ≢ 0 → e ≢ 1 → 2 ≤ e
two≤ zero e≢0 _ = ⊥-elim (e≢0 refl)
two≤ (suc zero) _ e≢1 = ⊥-elim (e≢1 refl)
two≤ (suc (suc e)) _ _ = s≤s (s≤s z≤n)

-- b < e·b for b > 0 and e ≥ 2.
lt-mul : ∀ e b → 0 < b → 2 ≤ e → b < e * b
lt-mul (suc (suc e)) (suc b) _ _ = ℕP.m<m+n (suc b) (s≤s z≤n)
lt-mul _ zero () _
lt-mul zero _ _ ()
lt-mul (suc zero) _ _ (s≤s ())

-- If gcd(k, d) ≠ 1, then g^k does not have order d. Write k = a·e and d = b·e with e = gcd(k, d).
-- Then (g^k)^b = g^(d·a) = 1 with 0 < b < d, contrary to the minimality of d for g^k.
fwd-core-at : ∀ {g d k} → Ord g d → ((e : ℕ) → e < d → (g ^ k) ^ e ≡ 𝟙 → e ≡ 0) →
  (gcd k d ∣ d) → (gcd k d ∣ k) → gcd k d ≢ 0 → gcd k d ≢ 1 → ⊥
fwd-core-at {g} {d} {k} (d>0 , gd , _) kmin eD eK e≢0 e≢1 = ≢0 b>0 (kmin b b<d kb)
  where
  open _∣_ eD renaming (quotient to b; equality to eqd)
  open _∣_ eK renaming (quotient to a; equality to eqk)
  b>0 : 0 < b
  b>0 = pos (λ b≡0 → ≢0 d>0 (trans eqd (cong (_* gcd k d) b≡0)))
  e≥2 : 2 ≤ gcd k d
  e≥2 = two≤ (gcd k d) e≢0 e≢1
  b<d : b < d
  b<d = subst (b <_) (trans (ℕP.*-comm (gcd k d) b) (sym eqd)) (lt-mul (gcd k d) b b>0 e≥2)
  kb-eq : k * b ≡ d * a
  kb-eq = trans (cong (_* b) eqk)
            (trans (solve 3 (λ x y z → (x :* z) :* y := (y :* z) :* x) refl a b (gcd k d))
                   (sym (cong (_* a) eqd)))
  kb : (g ^ k) ^ b ≡ 𝟙
  kb = trans (^-assocʳ g k b) (trans (cong (g ^_) kb-eq) (pow-mult {g} {d} gd a))

fwd-core : ∀ {g d k} → g ≢ 𝟘 → Ord g d → Ord (g ^ k) d → gcd k d ≢ 1 → ⊥
fwd-core {g} {d} {k} g≢0 ov (_ , _ , kmin) e≢1 =
  fwd-core-at {g} {d} {k} ov kmin (gcd[m,n]∣n k d) (gcd[m,n]∣m k d) (gcd[m,n]≢0 k d (inj₂ (≢0 (proj₁ ov)))) e≢1

-- The order of g^k is d exactly when gcd(k, d) = 1.
ord-pow-fwd : ∀ {g d} → g ≢ 𝟘 → Ord g d → ∀ k → Ord (g ^ k) d → gcd k d ≡ 1
ord-pow-fwd {g} {d} g≢0 ov k ok with ℕP._≟_ (gcd k d) 1
... | yes e≡1 = e≡1
... | no e≢1 = ⊥-elim (fwd-core {g} {d} {k} g≢0 ov ok e≢1)

------------------------------------------------------------------------
-- Counting elements of each order.

-- Membership in a unit list, and the orders of its elements.
ord-count : ∀ {U} → UnitList U → ∀ {x} → x ≢ 𝟘 → Σ ℕ (λ v → (v < suc (length U)) × Ord x v)
ord-count {U} units {x} x≢0 with ord-exists units x≢0
... | v , v≤N , ov = v , s≤s v≤N , ov

-- Σ_{d ≤ N} [ord x = d] = 1 for every nonzero x of the unit list.
sum-one : ∀ {U} → UnitList U → ∀ {x} → x ≢ 𝟘 → sumTo (λ d → ind (does (ord? x d))) (suc (length U)) ≡ 1
sum-one {U} units {x} x≢0 with ord-count units x≢0
... | v , v<T , ov = one-hot (λ t → Ord x t) (λ t → ord? x t) v (suc (length U)) (λ t ot → ord-unique ot ov) ov v<T

-- Σ_{d ≤ N} #{x ∈ U : ord x = d} = N.
total : ∀ {U} → UnitList U → sumTo (λ d → countL d U) (suc (length U)) ≡ length U
total {U} units = trans (swap-sum (λ d x → ind (does (ord? x d))) U (suc (length U)))
  (trans (sumL-cong (All.map (λ {x} x≢0 → sum-one units x≢0) (UnitList.nonzero units)))
         (sumL-one U))

-- A zero count for d ∤ N.
count-zero : ∀ {U} → UnitList U → ∀ d → ¬ (d ∣ length U) → countL d U ≡ 0
count-zero {U} units d ¬dN = sumL-zero (All.map (λ {x} x≢0 → ind-no (ord? x d) (λ ov → ¬dN (pow-divides {x} {d} {length U} ov (fermat units x≢0))))
                                              (UnitList.nonzero units))

-- Membership and uniqueness in the unit list.
not-in : ∀ {x} {U : List A} → All (λ z → x ≢ z) U → ∀ {y} → y ∈ U → x ≢ y
not-in (xz All.∷ _) (here refl) = xz
not-in (_ All.∷ xs) (there y∈) = not-in xs y∈

-- In a list without repetition, Σ_x [x = y]·f x = f y for y in the list.
unique-ind : ∀ {U : List A} → Unique U → ∀ {y} → y ∈ U → (f : A → ℕ) →
  sumL (λ x → ind (does (x ≟ y)) * f x) U ≡ f y
unique-ind {x ∷ U} (x≢U AllPairs.∷ uq) (here refl) f = trans (cong₂ _+_ hx (sumL-zero rest)) (ℕP.+-identityʳ (f x))
  where
  hx : ind (does (x ≟ x)) * f x ≡ f x
  hx = trans (cong (_* f x) (ind-yes (x ≟ x) refl)) (ℕP.*-identityˡ (f x))
  rest : All (λ z → ind (does (z ≟ x)) * f z ≡ 0) U
  rest = All.map (λ {z} xz → cong (_* f z) (ind-no (z ≟ x) (λ zx → xz (sym zx)))) x≢U
unique-ind {x ∷ U} (x≢U AllPairs.∷ uq) {y} (there y∈) f = cong₂ _+_ term0 (unique-ind uq y∈ f)
  where
  term0 : ind (does (x ≟ y)) * f x ≡ 0
  term0 = cong (_* f x) (ind-no (x ≟ y) (not-in x≢U y∈))

-- Either no element has order d, or some element of the list does.
dichotomy : ∀ d (L : List A) → countL d L ≡ 0 ⊎ Σ A (λ g → (g ∈ L) × Ord g d)
dichotomy d [] = inj₁ refl
dichotomy d (x ∷ L) with ord? x d
... | yes ox = inj₂ (x , here refl , ox)
... | no ¬ox with dichotomy d L
...   | inj₁ z = inj₁ (cong₂ _+_ (ind-no (ord? x d) ¬ox) z)
...   | inj₂ (g , g∈L , og) = inj₂ (g , there g∈L , og)

-- If g has order d, then exactly φ(d) elements of U have order d.
count-order : ∀ {U} → UnitList U → ∀ {g d} → g ∈ U → Ord g d → countL d U ≡ φ d
count-order {U} units {g} {d} g∈U ov = trans step1 (trans step2 (trans step3 step4))
  where
  g≢0 : g ≢ 𝟘
  g≢0 = nz (UnitList.nonzero units) g∈U
  F : ℕ → A → ℕ
  F k x = ind (does (x ≟ (g ^ k))) * ind (does (ord? x d))
  step1 : countL d U ≡ sumL (λ x → sumTo (λ k → F k x) d) U
  step1 = sumL-ext (λ x → sym (per-x g≢0 ov x)) U
  step2 : sumL (λ x → sumTo (λ k → F k x) d) U ≡ sumTo (λ k → sumL (F k) U) d
  step2 = sym (swap-sum F U d)
  step3 : sumTo (λ k → sumL (F k) U) d ≡ sumTo (λ k → ind (does (ord? (g ^ k) d))) d
  step3 = sumTo-cong d (λ k _ → unique-ind (UnitList.unique units)
            (UnitList.complete units (pow-nz g≢0 k)) (λ x → ind (does (ord? x d))))
  step4 : sumTo (λ k → ind (does (ord? (g ^ k) d))) d ≡ φ d
  step4 = sumTo-cong d (λ k _ → ind-iff (ord? (g ^ k) d) (ℕP._≟_ (gcd k d) 1)
            (ord-pow-fwd g≢0 ov k) (ord-pow-bwd g≢0 ov k))

-- The count is at most φ(d) when d ∣ N.
-- Without the divisibility hypothesis, the count is at most φ(d).
count-le-φ : ∀ {U} → UnitList U → ∀ d → countL d U ≤ φ d
count-le-φ {U} units d with dichotomy d U
... | inj₁ z = ℕP.≤-trans (ℕP.≤-reflexive z) z≤n
... | inj₂ (g , g∈U , og) = ℕP.≤-reflexive (count-order units g∈U og)

-- If P holds, the indicator of P times n is n.
ind-yes-mul : ∀ {P : Set} (P? : Dec P) → P → ∀ n → ind (does P?) * n ≡ n
ind-yes-mul P? p n = trans (cong (_* n) (ind-yes P? p)) (ℕP.*-identityˡ n)

count-le : ∀ {U} → UnitList U → ∀ d → countL d U ≤ ind (does (d ∣? length U)) * φ d
count-le {U} units d with d ∣? length U
... | no ¬dN = ℕP.≤-trans (ℕP.≤-reflexive (count-zero units d ¬dN)) z≤n
... | yes dN = ℕP.≤-trans (count-le-φ units d) (ℕP.≤-reflexive (sym (ℕP.*-identityˡ (φ d))))

-- φ(N) ≥ 1 for N ≥ 1: the index k with gcd(k, N) = 1 and k < N contributes to φ(N).
φ-term : ∀ N k → k < N → gcd k N ≡ 1 → 0 < φ N
φ-term N k k<N g1 = ℕP.≤-trans (ℕP.≤-reflexive (sym (ind-yes (ℕP._≟_ (gcd k N) 1) g1)))
  (sumTo-lower {λ j → ind (does (ℕP._≟_ (gcd j N) 1))} N k k<N)

φ-pos : ∀ N → 0 < N → 0 < φ N
φ-pos zero ()
φ-pos (suc zero) _ = φ-term 1 0 (s≤s z≤n) (∣1⇒≡1 (gcd[m,n]∣n 0 1))
φ-pos (suc (suc n)) _ = φ-term (suc (suc n)) 1 (s≤s (s≤s z≤n)) (∣1⇒≡1 (gcd[m,n]∣m 1 (suc (suc n))))

1≰0 : ¬ (1 ≤ 0)
1≰0 ()

-- Existence of an element of order |U|: the counts c_d = #{x : ord x = d} satisfy c_d ≤ φ(d)
-- termwise (`count-le`), Σ_d c_d = |U| (`total`), and Σ_{d∣N} φ(d) = N (`divisor-sum`).
exists-order : ∀ {U} → UnitList U → Σ A (λ g → (g ∈ U) × Ord g (length U))
exists-order {U} units = from (dichotomy (length U) U)
  where
  N = length U
  N>0 : 0 < N
  N>0 = nonempty (UnitList.complete units nontrivial)
  strict : countL N U < ind (does (N ∣? N)) * φ N → ⊥
  strict lt = ℕP.n≮n N (subst₂ _<_ (total units) (divisor-sum N N>0)
                (sumTo-strict {f = λ d → countL d U} {g = λ d → ind (does (d ∣? N)) * φ d} (suc N) N
                (λ d _ → count-le units d) (ℕP.n<1+n N) lt))
  big : φ N ≤ countL N U
  big = ℕP.≮⇒≥ (λ lt → strict (subst (countL N U <_) (sym (trans (cong (_* φ N) (ind-yes (N ∣? N) (n∣n {N})))
                                                             (ℕP.*-identityˡ (φ N)))) lt))
  from : countL N U ≡ 0 ⊎ Σ A (λ g → (g ∈ U) × Ord g N) → Σ A (λ g → (g ∈ U) × Ord g N)
  from (inj₁ z) = ⊥-elim (1≰0 (subst (λ m → 1 ≤ m) z (ℕP.≤-trans (φ-pos N N>0) big)))
  from (inj₂ e) = e

cyclic-at : ∀ {U} → UnitList U → ∀ {g} → g ∈ U → Ord g (length U) →
  Σ A (λ h → (h ≢ 𝟘) × (∀ x → x ≢ 𝟘 → Σ ℕ (λ k → h ^ k ≡ x)))
cyclic-at {U} units {g} g∈U og = g , g≢0 , λ x x≢0 → power-of (cover g≢0 og x (fermat units x≢0))
  where
  g≢0 : g ≢ 𝟘
  g≢0 = nz (UnitList.nonzero units) g∈U
  power-of : ∀ {x} → Σ ℕ (λ k → (k < length U) × (g ^ k ≡ x)) → Σ ℕ (λ k → g ^ k ≡ x)
  power-of (k , _ , gk) = k , gk

-- The multiplicative group of a finite field is cyclic: it has a generator g, and every nonzero
-- element is a power of g.
cyclic : ∀ {U} → UnitList U → Σ A (λ g → (g ≢ 𝟘) × (∀ x → x ≢ 𝟘 → Σ ℕ (λ k → g ^ k ≡ x)))
cyclic units = cyclic-at units (proj₁ (proj₂ (exists-order units))) (proj₂ (proj₂ (exists-order units)))
