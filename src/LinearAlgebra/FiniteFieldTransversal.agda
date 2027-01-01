{-# OPTIONS --safe --without-K #-}
-- Coset representatives of the m-th powers in the unit group of a finite field.
--
-- Let U be the list of nonzero elements of a field, N = |U|, and let g have order N. Put
-- r = gcd(m, N) and let H = {y^m : y ≠ 0} be the subgroup of m-th powers. Then g^0, …, g^(r−1)
-- are representatives of the cosets of H in F^× (`transversal-cover`, `transversal-distinct`):
--   * every nonzero x equals g^j · y^m for some j < r and some y ≠ 0;
--   * if g^i · y^m = g^j · z^m with i, j < r, then i = j.
-- Proof of distinctness: raise both sides to the power p = N / r. Then (y^m)^p = y^(mp) = 1,
-- because mp is a multiple of N. So g^(ip) = g^(jp), and ip, jp < N gives i = j.
-- Proof of covering: a Bézout identity m·a ≡ r (mod N) gives (g^(ac))^m = g^(cr) for every c.
--
-- References: the coset structure of F_q^× / (F_q^×)^m is in Lidl–Niederreiter, Finite Fields,
-- 2nd ed., 1997, Ch. 2 (theorem number not checked). The argument here is an in-house proof.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary using (yes; no; ¬_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _<_; _≤_; z≤n; s≤s; NonZero; ≢-nonZero)
import Data.Nat.Properties as ℕP
import Data.Nat.DivMod as DM
open import Data.Nat.DivMod using (_%_; _/_)
open import Data.Nat.Divisibility using (_∣_)
open import Data.Nat.GCD using (gcd; gcd[m,n]∣m; gcd[m,n]∣n; gcd[m,n]≢0)
import Data.Nat.GCD as GCD
open import Data.List.Base using (List; length)
open import Data.Nat.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)

module LinearAlgebra.FiniteFieldTransversal {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField }) using (*-assoc; *-comm; *-identityˡ; *-identityʳ; semiring)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-homo-*; ^-assocʳ)

open import LinearAlgebra.FiniteFieldUnits isField _≟_ inverse nontrivial
open import LinearAlgebra.FiniteFieldOrder isField _≟_ inverse nontrivial
open import LinearAlgebra.FiniteFieldCyclic isField _≟_ inverse nontrivial

------------------------------------------------------------------------
-- Integer identities.

-- Every N > 0 is n + 1 for some n.
suc-view : ∀ N → 0 < N → Σ ℕ (λ n → N ≡ n + 1)
suc-view zero ()
suc-view (suc k) _ = k , sym (ℕP.+-comm k 1)

-- Bézout in the form m·a + N·r ≡ r + N·b with r = gcd(m, N), for N = n + 1.
bez : ∀ m n → Σ ℕ (λ a → Σ ℕ (λ b → m * a + (n + 1) * gcd m (n + 1) ≡ gcd m (n + 1) + (n + 1) * b))
bez m n with GCD.Bézout.identity (GCD.gcd-GCD m (n + 1))
... | GCD.Bézout.Identity.+- x y eq = x , y + gcd m (n + 1) , trans step1 step2
  where
  step1 : m * x + (n + 1) * gcd m (n + 1) ≡ (gcd m (n + 1) + y * (n + 1)) + (n + 1) * gcd m (n + 1)
  step1 = cong (_+ ((n + 1) * gcd m (n + 1))) (trans (ℕP.*-comm m x) (sym eq))
  step2 : (gcd m (n + 1) + y * (n + 1)) + (n + 1) * gcd m (n + 1) ≡ gcd m (n + 1) + (n + 1) * (y + gcd m (n + 1))
  step2 = solve 3 (λ r y n → ((r :+ (y :* (n :+ con 1))) :+ ((n :+ con 1) :* r)) := (r :+ ((n :+ con 1) :* (y :+ r))))
            refl (gcd m (n + 1)) y n
... | GCD.Bézout.Identity.-+ x y eq = n * x , n * y , trans s1 (trans s2 s3)
  where
  h : m * x + gcd m (n + 1) ≡ y * (n + 1)
  h = trans (trans (ℕP.+-comm (m * x) (gcd m (n + 1))) (cong (gcd m (n + 1) +_) (ℕP.*-comm m x))) eq
  s1 : m * (n * x) + (n + 1) * gcd m (n + 1) ≡ n * (m * x + gcd m (n + 1)) + gcd m (n + 1)
  s1 = solve 4 (λ m x n r → ((m :* (n :* x)) :+ ((n :+ con 1) :* r)) := ((n :* ((m :* x) :+ r)) :+ r))
         refl m x n (gcd m (n + 1))
  s2 : n * (m * x + gcd m (n + 1)) + gcd m (n + 1) ≡ n * (y * (n + 1)) + gcd m (n + 1)
  s2 = cong (λ t → n * t + gcd m (n + 1)) h
  s3 : n * (y * (n + 1)) + gcd m (n + 1) ≡ gcd m (n + 1) + (n + 1) * (n * y)
  s3 = solve 3 (λ n y r → ((n :* (y :* (n :+ con 1))) :+ r) := (r :+ ((n :+ con 1) :* (n :* y))))
         refl n y (gcd m (n + 1))

-- Bézout for an arbitrary N > 0.
bez-N : ∀ m N → 0 < N → Σ ℕ (λ a → Σ ℕ (λ b → m * a + N * gcd m N ≡ gcd m N + N * b))
bez-N m N N>0 = at (suc-view N N>0)
  where
  P : ℕ → Set
  P M = Σ ℕ (λ a → Σ ℕ (λ b → m * a + M * gcd m M ≡ gcd m M + M * b))
  at : Σ ℕ (λ n → N ≡ n + 1) → P N
  at (n , eqN) = subst P (sym eqN) (bez m n)

------------------------------------------------------------------------
-- Powers.

-- (ab)^p = a^p b^p.
mix : ∀ (a b c d : A) → (a ⊗ b) ⊗ (c ⊗ d) ≡ (a ⊗ c) ⊗ (b ⊗ d)
mix a b c d = trans (*-assoc a b (c ⊗ d))
  (trans (cong (a ⊗_) (trans (sym (*-assoc b c d)) (trans (cong (_⊗ d) (*-comm b c)) (*-assoc c b d))))
    (sym (*-assoc a c (b ⊗ d))))

pdist : ∀ (a b : A) (p : ℕ) → (a ⊗ b) ^ p ≡ (a ^ p) ⊗ (b ^ p)
pdist a b zero = sym (*-identityˡ 𝟙)
pdist a b (suc p) = trans (cong ((a ⊗ b) ⊗_) (pdist a b p)) (mix a b (a ^ p) (b ^ p))

-- Exponents congruent modulo the order give equal powers.
pexp : ∀ {g d} → Ord g d → ∀ (e1 e2 t1 t2 : ℕ) → e1 + d * t1 ≡ e2 + d * t2 → g ^ e1 ≡ g ^ e2
pexp {g} {d} (_ , gd , _) e1 e2 t1 t2 eq =
  trans (sym (*-identityʳ (g ^ e1)))
  (trans (cong ((g ^ e1) ⊗_) (sym (pow-mult {g} {d} gd t1)))
  (trans (sym (^-homo-* g e1 (d * t1)))
  (trans (cong (g ^_) eq)
  (trans (^-homo-* g e2 (d * t2))
  (trans (cong ((g ^ e2) ⊗_) (pow-mult {g} {d} gd t2))
         (*-identityʳ (g ^ e2)))))))

------------------------------------------------------------------------
-- Covering.

-- Every g^k is g^j · y^m with j = k mod r and y = g^(ac), where m a ≡ r (mod d).
cov-core : ∀ {g d} → g ≢ 𝟘 → Ord g d → ∀ m k →
  Σ ℕ (λ j → (j < gcd m d) × Σ A (λ y → (y ≢ 𝟘) × (g ^ k ≡ (g ^ j) ⊗ (y ^ m))))
cov-core {g} {d} g≢0 ov@(d>0 , gd , _) m k = (_%_ k r {{r≢0'}}) , DM.m%n<n k r {{r≢0'}} , g ^ (a * c) , pow-nz g≢0 (a * c) , eqk
  where
  r : ℕ
  r = gcd m d
  r>0 : 0 < r
  r>0 = pos (gcd[m,n]≢0 m d (inj₂ (λ d≡0 → ℕP.<⇒≢ d>0 (sym d≡0))))
  r≢0 : r ≢ 0
  r≢0 r≡0 = ℕP.<⇒≢ r>0 (sym r≡0)
  r≢0' : NonZero r
  r≢0' = ≢-nonZero r≢0
  bz : Σ ℕ (λ a → Σ ℕ (λ b → m * a + d * gcd m d ≡ gcd m d + d * b))
  bz = bez-N m d d>0
  a : ℕ
  a = proj₁ bz
  b : ℕ
  b = proj₁ (proj₂ bz)
  eqB : m * a + d * r ≡ r + d * b
  eqB = proj₂ (proj₂ bz)
  c : ℕ
  c = (_/_ k r {{r≢0'}})
  kdiv : k ≡ (_%_ k r {{r≢0'}}) + c * r
  kdiv = DM.m≡m%n+[m/n]*n k r {{r≢0'}}
  hb : c * (m * a + d * r) ≡ c * (r + d * b)
  hb = cong (c *_) eqB
  ringL : c * r + d * (c * b) ≡ c * (r + d * b)
  ringL = solve 4 (λ c r d b → ((c :* r) :+ (d :* (c :* b))) := (c :* (r :+ (d :* b)))) refl c r d b
  ringR : (a * c) * m + d * (c * r) ≡ c * (m * a + d * r)
  ringR = solve 5 (λ a c m d r → (((a :* c) :* m) :+ (d :* (c :* r))) := (c :* ((m :* a) :+ (d :* r))))
            refl a c m d r
  e-eq : c * r + d * (c * b) ≡ (a * c) * m + d * (c * r)
  e-eq = trans ringL (trans (sym hb) (sym ringR))
  eqk : g ^ k ≡ (g ^ (_%_ k r {{r≢0'}})) ⊗ ((g ^ (a * c)) ^ m)
  eqk = trans (cong (g ^_) kdiv)
        (trans (^-homo-* g (_%_ k r {{r≢0'}}) (c * r))
        (cong ((g ^ (_%_ k r {{r≢0'}})) ⊗_) (trans (pexp ov (c * r) ((a * c) * m) (c * b) (c * r) e-eq)
                                              (sym (^-assocʳ g (a * c) m)))))

-- Covering: every nonzero x is g^j · y^m with j < gcd(m, N) and y ≠ 0.
cov-fin : ∀ {g d} → g ≢ 𝟘 → Ord g d → ∀ m x → Σ ℕ (λ k → (k < d) × (g ^ k ≡ x)) →
  Σ ℕ (λ j → (j < gcd m d) × Σ A (λ y → (y ≢ 𝟘) × (x ≡ (g ^ j) ⊗ (y ^ m))))
cov-fin {g} {d} g≢0 ov m x (k , _ , gk) = proj₁ core , proj₁ (proj₂ core) , proj₁ (proj₂ (proj₂ core)) ,
  proj₁ (proj₂ (proj₂ (proj₂ core))) , trans (sym gk) (proj₂ (proj₂ (proj₂ (proj₂ core))))
  where
  core = cov-core g≢0 ov m k

transversal-cover : ∀ {U} → UnitList U → ∀ {g} → g ≢ 𝟘 → Ord g (length U) → ∀ m x → x ≢ 𝟘 →
  Σ ℕ (λ j → (j < gcd m (length U)) × Σ A (λ y → (y ≢ 𝟘) × (x ≡ (g ^ j) ⊗ (y ^ m))))
transversal-cover units g≢0 ov m x x≢0 = cov-fin g≢0 ov m x (cover g≢0 ov x (fermat units x≢0))

-- Distinctness: g^i y^m = g^j z^m with i, j < gcd(m, N) forces i = j.
transversal-distinct : ∀ {U} → UnitList U → ∀ {g} → g ≢ 𝟘 → Ord g (length U) → ∀ m {i j} →
  i < gcd m (length U) → j < gcd m (length U) → ∀ {y z} → y ≢ 𝟘 → z ≢ 𝟘 →
  (g ^ i) ⊗ (y ^ m) ≡ (g ^ j) ⊗ (z ^ m) → i ≡ j
transversal-distinct {U} units {g} g≢0 ov@(N>0 , gN , gmin) m {i} {j} i<r j<r {y} {z} y≢0 z≢0 eq =
  ℕP.*-cancelʳ-≡ i j p {{p≢0'}} ip≡jp
  where
  N : ℕ
  N = length U
  r : ℕ
  r = gcd m N
  open _∣_ (gcd[m,n]∣n m N) renaming (quotient to p; equality to eqNp)
  open _∣_ (gcd[m,n]∣m m N) renaming (quotient to q; equality to eqm)
  p≢0 : p ≢ 0
  p≢0 p≡0 = ℕP.<⇒≢ N>0 (sym (trans eqNp (cong (_* r) p≡0)))
  p≢0' : NonZero p
  p≢0' = ≢-nonZero p≢0
  ypow : ∀ {w} → w ≢ 𝟘 → w ^ (m * p) ≡ 𝟙
  ypow {w} w≢0 = trans (cong (w ^_) mp) (pow-mult {w} {N} (fermat units w≢0) q)
    where
    mp : m * p ≡ N * q
    mp = trans (cong (_* p) eqm) (trans (solve 3 (λ q r p → ((q :* r) :* p) := ((p :* r) :* q)) refl q r p)
                                   (cong (_* q) (sym eqNp)))
  ypm : (y ^ m) ^ p ≡ 𝟙
  ypm = trans (^-assocʳ y m p) (ypow y≢0)
  zpm : (z ^ m) ^ p ≡ 𝟙
  zpm = trans (^-assocʳ z m p) (ypow z≢0)
  E : ((g ^ i) ^ p) ⊗ ((y ^ m) ^ p) ≡ ((g ^ j) ^ p) ⊗ ((z ^ m) ^ p)
  E = trans (sym (pdist (g ^ i) (y ^ m) p)) (trans (cong (_^ p) eq) (pdist (g ^ j) (z ^ m) p))
  eqp : (g ^ i) ^ p ≡ (g ^ j) ^ p
  eqp = trans (sym (*-identityʳ ((g ^ i) ^ p)))
        (trans (cong (((g ^ i) ^ p) ⊗_) (sym ypm))
        (trans E
        (trans (cong (((g ^ j) ^ p) ⊗_) zpm) (*-identityʳ ((g ^ j) ^ p)))))
  gip : g ^ (i * p) ≡ g ^ (j * p)
  gip = trans (sym (^-assocʳ g i p)) (trans eqp (^-assocʳ g j p))
  lt-i : i * p < N
  lt-i = subst (i * p <_) (sym eqNp) (subst (_< p * r) (ℕP.*-comm p i) (ℕP.*-monoʳ-< p {{p≢0'}} i<r))
  lt-j : j * p < N
  lt-j = subst (j * p <_) (sym eqNp) (subst (_< p * r) (ℕP.*-comm p j) (ℕP.*-monoʳ-< p {{p≢0'}} j<r))
  ip≡jp : i * p ≡ j * p
  ip≡jp = pow-inj g≢0 ov lt-i lt-j gip
