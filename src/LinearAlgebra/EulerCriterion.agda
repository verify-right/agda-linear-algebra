{-# OPTIONS --safe --without-K #-}
-- Euler's criterion in a finite field of odd order q = 2E + 1.
--
-- For x ≠ 0, x^E is 1 or −1 (`power-dichotomy`), and x is a nonzero square
-- iff x^E = 1 (`square-iff-power-one`, `square-of-power-one`,
-- `nonsquare-power`). Hence every x is
-- 0, or has x^E = 1, or has x^E = −1 (`cover`).
--
-- Proof. Frobenius x^q = x gives (x^E)² = x^(2E) = 1 for x ≠ 0, and a ring
-- without zero divisors has only the square roots ±1 of 1. If x = a² then
-- x^E = (a^E)² = 1. Conversely, order Fin q by toℕ and call a "positive" if
-- toℕ a < toℕ (−a). Squaring is injective on positive elements and on
-- non-positive elements (a² = b² gives b = ±a; the case b = −a contradicts
-- the order). The q elements split into the positive ones P and the
-- non-positive ones N. The squares of P are distinct roots of X^E − 1, so
-- |P| ≤ E; the squares of N are distinct roots of X^(E+1) − X, so
-- |N| ≤ E + 1. With |P| + |N| = 2E + 1 this gives |P| ≥ E. If x^E = 1 were
-- not a square, x and the squares of P would be E + 1 distinct roots of
-- X^E − 1, contradicting the root bound.
-- Reference: K. Ireland and M. Rosen, A Classical Introduction to Modern
--   Number Theory, 2nd ed., GTM 84, 1990, Chapter 4, Proposition 4.2.1
--   (Euler's criterion); the counting argument follows Lidl and
--   Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 1.15 and Lemma 2.3.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.EulerCriterion {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  (E : ℕ) (q≡ : q ≡ suc (E + E))
  where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (foldr; replicate)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; Dec)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Binary.PropositionalEquality using (module ≡-Reasoning)
open ≡-Reasoning

open import LinearAlgebra.FiniteFieldFrobenius isField inverse 1≢0 using (frobenius; Field)
open import LinearAlgebra.FieldIntegral isField inverse using (integral)
open CommutativeRing Field renaming (_+_ to _⊞_) using (_*_; -_; 0#; 1#; +-assoc; +-identityˡ; +-identityʳ; *-assoc; *-comm; *-identityˡ; *-identityʳ; zeroˡ; zeroʳ; distribˡ; distribʳ; -‿inverseˡ; -‿inverseʳ; *-commutativeSemigroup)
open import Algebra.Properties.Ring (CommutativeRing.ring Field) using (-‿distribˡ-*)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (medial)

-- x^n.
pow : ℕ → Fin q → Fin q
pow n x = foldr _*_ 1# (replicate n x)

pow-+ : ∀ m n x → pow (m + n) x ≡ pow m x * pow n x
pow-+ ℕ.zero n x = sym (*-identityˡ _)
  where import Data.Nat.Base as ℕ
pow-+ (suc m) n x = trans (cong (x *_) (pow-+ m n x)) (sym (*-assoc x _ _))

pow-* : ∀ n a b → pow n (a * b) ≡ pow n a * pow n b
pow-* ℕ.zero a b = sym (*-identityˡ 1#)
  where import Data.Nat.Base as ℕ
pow-* (suc n) a b = trans (cong ((a * b) *_) (pow-* n a b)) (medial a b _ _)

-- (a ⊞ −b)(a ⊞ b) = a² − b².
diff-squares : ∀ a b → (a ⊞ - b) * (a ⊞ b) ≡ a * a ⊞ - (b * b)
diff-squares a b = begin
  (a ⊞ - b) * (a ⊞ b)                          ≡⟨ distribˡ (a ⊞ - b) a b ⟩
  (a ⊞ - b) * a ⊞ (a ⊞ - b) * b                ≡⟨ cong₂ _⊞_ (distribʳ a a (- b)) (distribʳ b a (- b)) ⟩
  (a * a ⊞ (- b) * a) ⊞ (a * b ⊞ (- b) * b)    ≡⟨ cong₂ _⊞_ (cong (a * a ⊞_) (sym (-‿distribˡ-* b a))) (cong (a * b ⊞_) (sym (-‿distribˡ-* b b))) ⟩
  (a * a ⊞ - (b * a)) ⊞ (a * b ⊞ - (b * b))    ≡⟨ +-assoc (a * a) (- (b * a)) _ ⟩
  a * a ⊞ (- (b * a) ⊞ (a * b ⊞ - (b * b)))    ≡⟨ cong (a * a ⊞_) (sym (+-assoc (- (b * a)) (a * b) _)) ⟩
  a * a ⊞ ((- (b * a) ⊞ a * b) ⊞ - (b * b))    ≡⟨ cong (a * a ⊞_) (cong (_⊞ - (b * b)) (trans (cong (- (b * a) ⊞_) (*-comm a b)) (-‿inverseˡ (b * a)))) ⟩
  a * a ⊞ (0# ⊞ - (b * b))                     ≡⟨ cong (a * a ⊞_) (+-identityˡ _) ⟩
  a * a ⊞ - (b * b)                            ∎

-- a² = b² ⇒ a = b or a = −b.
square-root-pair : ∀ a b → a * a ≡ b * b → a ≡ b ⊎ a ≡ - b
square-root-pair a b e with (a ⊞ - b) ≟ 0# | (a ⊞ b) ≟ 0#
... | yes d | _ = inj₁ (begin
  a                  ≡⟨ sym (+-identityʳ a) ⟩
  a ⊞ 0#             ≡⟨ cong (a ⊞_) (sym (-‿inverseˡ b)) ⟩
  a ⊞ (- b ⊞ b)      ≡⟨ sym (+-assoc a (- b) b) ⟩
  (a ⊞ - b) ⊞ b      ≡⟨ cong (_⊞ b) d ⟩
  0# ⊞ b             ≡⟨ +-identityˡ b ⟩
  b                  ∎)
... | no _ | yes s = inj₂ (begin
  a                  ≡⟨ sym (+-identityʳ a) ⟩
  a ⊞ 0#             ≡⟨ cong (a ⊞_) (sym (-‿inverseʳ b)) ⟩
  a ⊞ (b ⊞ - b)      ≡⟨ sym (+-assoc a b (- b)) ⟩
  (a ⊞ b) ⊞ - b      ≡⟨ cong (_⊞ - b) s ⟩
  0# ⊞ - b           ≡⟨ +-identityˡ _ ⟩
  - b                ∎)
... | no d | no s = ⊥-elim (integral d s (trans (diff-squares a b) (trans (cong (_⊞ - (b * b)) e) (-‿inverseʳ (b * b)))))

-- For a ≠ 0: (a^E)² = 1.
power-square : ∀ a → a ≢ 0# → pow E a * pow E a ≡ 1#
power-square a a≢0 = cancel (begin
  a * (pow E a * pow E a)  ≡⟨ cong (a *_) (sym (pow-+ E E a)) ⟩
  a * pow (E + E) a        ≡⟨ subst (λ n → pow n a ≡ a) q≡ (frobenius a) ⟩
  a                        ≡⟨ sym (*-identityʳ a) ⟩
  a * 1#                   ∎)
  where
  a′ = proj₁ (inverse a a≢0)
  aa′ = proj₂ (inverse a a≢0)
  cancel : ∀ {y z} → a * y ≡ a * z → y ≡ z
  cancel {y} {z} e = begin
    y             ≡⟨ sym (*-identityˡ y) ⟩
    1# * y        ≡⟨ cong (_* y) (sym (trans (*-comm a′ a) aa′)) ⟩
    (a′ * a) * y  ≡⟨ *-assoc a′ a y ⟩
    a′ * (a * y)  ≡⟨ cong (a′ *_) e ⟩
    a′ * (a * z)  ≡⟨ sym (*-assoc a′ a z) ⟩
    (a′ * a) * z  ≡⟨ cong (_* z) (trans (*-comm a′ a) aa′) ⟩
    1# * z        ≡⟨ *-identityˡ z ⟩
    z             ∎

-- w² = 1 ⇒ w = 1 or w = −1.
one-roots : ∀ w → w * w ≡ 1# → w ≡ 1# ⊎ w ≡ - 1#
one-roots w e = square-root-pair w 1# (trans e (sym (*-identityˡ 1#))) 

power-dichotomy : ∀ x → x ≢ 0# → pow E x ≡ 1# ⊎ pow E x ≡ - 1#
power-dichotomy x x≢0 = one-roots (pow E x) (power-square x x≢0)

-- Every x is 0, or has x^E = 1, or has x^E = −1.
cover : ∀ x → x ≡ 0# ⊎ (pow E x ≡ 1# ⊎ pow E x ≡ - 1#)
cover x with x ≟ 0#
... | yes z = inj₁ z
... | no nz = inj₂ (power-dichotomy x nz)

-- A nonzero square has x^E = 1.
square-power : ∀ a → a ≢ 0# → pow E (a * a) ≡ 1#
square-power a a≢0 = trans (pow-* E a a) (power-square a a≢0)

------------------------------------------------------------------------
-- Every x with x^E = 1 is a nonzero square.

open import Data.Nat.Base using (zero; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base using (toℕ)
open import Data.Fin.Properties using (toℕ-injective)
open import Data.List.Base using (List; []; _∷_; map; filter; length; _++_; allFin)
open import Data.List.Properties using (length-map; length-tabulate)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (allFin⁺)
open import Data.List.Relation.Unary.Any using (Any; any?; here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-map⁻; ∈-filter⁻)
open import Relation.Nullary using (¬_)
import Level
open import Relation.Unary using (Pred; Decidable)
open import Relation.Unary.Properties using (∁?)
open import Relation.Nullary.Negation using (contradiction)
open import Algebra.Properties.Ring (CommutativeRing.ring Field) using (-‿involutive)

-- Polynomials X^n − X^m.
import Algebra.Polynomial.Base isField as Pl
import Algebra.Polynomial.Roots isField _≟_ as R
open Pl using (Poly; coeff; eval; _+ₚ_; -ₚ_)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; degree-at)
private module Dom = R.Domain 1≢0 integral

xpow : ℕ → Poly
xpow n = replicate n 0# ++ 1# ∷ []

eval-xpow : ∀ n x → eval (xpow n) x ≡ pow n x
eval-xpow zero x = trans (cong (1# ⊞_) (zeroʳ x)) (+-identityʳ 1#)
eval-xpow (suc n) x = trans (+-identityˡ _) (cong (x *_) (eval-xpow n x))

coeff-xpow-self : ∀ n → coeff (xpow n) n ≡ 1#
coeff-xpow-self zero = refl
coeff-xpow-self (suc n) = coeff-xpow-self n

coeff-xpow-above : ∀ n m → n < m → coeff (xpow n) m ≡ 0#
coeff-xpow-above zero (suc m) _ = refl
coeff-xpow-above (suc n) (suc m) (s≤s lt) = coeff-xpow-above n m lt

neg-zero : - 0# ≡ 0#
neg-zero = trans (sym (+-identityˡ _)) (-‿inverseʳ 0#)

diff : ℕ → ℕ → Poly
diff n m = xpow n +ₚ (-ₚ xpow m)

eval-diff : ∀ n m x → eval (diff n m) x ≡ pow n x ⊞ - pow m x
eval-diff n m x = trans (Pl.eval-+ (xpow n) (-ₚ xpow m) x)
  (cong₂ _⊞_ (eval-xpow n x) (trans (Pl.eval-neg (xpow m) x) (cong -_ (eval-xpow m x))))

coeff-diff : ∀ n m k → coeff (diff n m) k ≡ coeff (xpow n) k ⊞ - coeff (xpow m) k
coeff-diff n m k = trans (Pl.coeff-+ (xpow n) (-ₚ xpow m) k) (cong (coeff (xpow n) k ⊞_) (Pl.coeff-neg (xpow m) k))

diff-degree : ∀ n m → m < n → Degree (diff n m) n
diff-degree n m lt = degree-at
  (λ z → 1≢0 (trans (sym (trans (cong (1# ⊞_) (trans (cong -_ (coeff-xpow-above m n lt)) neg-zero)) (+-identityʳ 1#)))
    (trans (cong₂ _⊞_ (sym (coeff-xpow-self n)) refl) (trans (sym (coeff-diff n m n)) z)) ))
  (λ k n<k → trans (coeff-diff n m k)
    (trans (cong₂ _⊞_ (coeff-xpow-above n k n<k) (trans (cong -_ (coeff-xpow-above m k (ℕP.<-trans lt n<k))) neg-zero))
      (+-identityʳ 0#)))

------------------------------------------------------------------------
-- Counting: squares of positive and non-positive elements.

-- a is positive when toℕ a < toℕ (−a); 0 is not positive.
Pos : Fin q → Set
Pos a = toℕ a < toℕ (- a)

Pos? : Decidable Pos
Pos? a = toℕ a ℕP.<? toℕ (- a)

-- Squares of a,b ∈ Q coincide only if a = b.
Injective-on : Pred (Fin q) _ → Set
Injective-on Q = ∀ {a b} → Q a → Q b → a * a ≡ b * b → a ≡ b

-ˢ-involutive : ∀ a → - (- a) ≡ a
-ˢ-involutive = -‿involutive

inj-pos : Injective-on Pos
inj-pos {a} {b} pa pb e with square-root-pair a b e
... | inj₁ ab = ab
... | inj₂ ab = ⊥-elim (ℕP.<-asym (subst (λ c → toℕ a < toℕ c) (trans (cong -_ ab) (-ˢ-involutive b)) pa)
                                  (subst (λ c → toℕ b < toℕ c) (sym ab) pb))

inj-nonpos : Injective-on (λ a → ¬ Pos a)
inj-nonpos {a} {b} na nb e with square-root-pair a b e
... | inj₁ ab = ab
... | inj₂ ab = toℕ-injective (ℕP.≤-antisym
  (subst (λ c → toℕ c ℕ.≤ toℕ b) (sym ab) (ℕP.≮⇒≥ nb))
  (subst (λ c → toℕ c ℕ.≤ toℕ a) (trans (cong -_ ab) (-ˢ-involutive b)) (ℕP.≮⇒≥ na)))
  where import Data.Nat.Base as ℕ

-- Squaring is injective on a list of distinct elements of Q.
sq-distinct : ∀ {Q : Pred (Fin q) _} → Injective-on Q → ∀ {xs} →
  AllPairs _≢_ xs → All Q xs → AllPairs _≢_ (map (λ a → a * a) xs)
sq-distinct inj [] [] = []
sq-distinct {Q} inj {a ∷ xs} (a≢ ∷ ds) (qa ∷ qs) = AllP.map⁺ (go xs a≢ qs) ∷ sq-distinct inj ds qs
  where
  go : ∀ ys → All (a ≢_) ys → All Q ys → All (λ b → a * a ≢ b * b) ys
  go [] [] [] = []
  go (b ∷ ys) (n ∷ ns) (qb ∷ qbs) = (λ e → n (inj qa qb e)) ∷ go ys ns qbs

-- Roots.
g-root : ∀ y → pow E y ≡ 1# → eval (diff E 0) y ≡ 0#
g-root y p = trans (eval-diff E 0 y) (trans (cong (_⊞ - 1#) p) (-‿inverseʳ 1#))

f-root : ∀ y → pow (suc E) y ≡ y → eval (diff (suc E) 1) y ≡ 0#
f-root y p = trans (eval-diff (suc E) 1 y)
  (trans (cong₂ _⊞_ p (cong -_ (*-identityʳ y))) (-‿inverseʳ y))

open import Data.Nat.Properties using (+-suc)

-- (a²)^(E+1) = a² (Frobenius).
square-fixed : ∀ a → pow (suc E) (a * a) ≡ a * a
square-fixed a = trans (pow-* (suc E) a a) (trans (sym (pow-+ (suc E) (suc E) a))
  (trans (cong (λ n → pow n a) (trans (cong suc (+-suc E E)) (cong suc (sym q≡))))
    (cong (a *_) (frobenius a))))

pos≢0 : ∀ {a} → Pos a → a ≢ 0#
pos≢0 {a} p refl = ℕP.<-irrefl (cong toℕ (sym neg-zero)) p

E≥1 : 1 ≤ E
E≥1 = go E q≡
  where
  fin1 : ∀ n → n ≡ 1 → (a b : Fin n) → a ≡ b
  fin1 .1 refl Fin.zero Fin.zero = refl
    where import Data.Fin.Base as Fin
  go : ∀ n → q ≡ suc (n + n) → 1 ≤ n
  go zero e = ⊥-elim (1≢0 (fin1 q e 𝟙 𝟘))
  go (suc n) _ = s≤s z≤n

split-length : ∀ {P : Pred (Fin q) Level.zero} (P? : Decidable P) xs →
  length (filter P? xs) + length (filter (∁? P?) xs) ≡ length xs
split-length P? [] = refl
split-length P? (x ∷ xs) with P? x | split-length P? xs
... | yes _ | ih = cong suc ih
... | no _ | ih = trans (+-suc _ _) (cong suc ih)

private
  xs = allFin q
  ps = filter Pos? xs
  sq : Fin q → Fin q
  sq a = a * a

  ps-all : All Pos ps
  ps-all = AllP.all-filter Pos? xs

  ps-distinct : AllPairs _≢_ (map sq ps)
  ps-distinct = sq-distinct inj-pos (AllPairsP.filter⁺ Pos? (allFin⁺ q)) ps-all

  ps-roots : All (λ y → eval (diff E 0) y ≡ 0#) (map sq ps)
  ps-roots = AllP.map⁺ (All.map (λ {a} pa → g-root (sq a) (square-power a (pos≢0 pa))) ps-all)

  -- At most E positive elements: their squares are roots of X^E − 1.
  ps-upper : length ps ≤ E
  ps-upper = subst (_≤ E) (length-map sq ps)
    (Dom.roots-bound (map sq ps) (diff-degree E 0 E≥1) ps-distinct ps-roots)

  ns = filter (∁? Pos?) xs

  ns-all : All (λ a → ¬ Pos a) ns
  ns-all = AllP.all-filter (∁? Pos?) xs

  ns-roots : All (λ y → eval (diff (suc E) 1) y ≡ 0#) (map sq ns)
  ns-roots = AllP.map⁺ (All.map (λ {a} _ → f-root (sq a) (square-fixed a)) ns-all)

  -- At most E + 1 non-positive elements: their squares are roots of X^(E+1) − X.
  ns-upper : length ns ≤ suc E
  ns-upper = subst (_≤ suc E) (length-map sq ns)
    (Dom.roots-bound (map sq ns) (diff-degree (suc E) 1 (s≤s E≥1))
      (sq-distinct inj-nonpos (AllPairsP.filter⁺ (∁? Pos?) (allFin⁺ q)) ns-all) ns-roots)

  total : length ps + length ns ≡ q
  total = trans (split-length Pos? xs) (length-tabulate (λ i → i))

  ps-lower : E ≤ length ps
  ps-lower = ℕP.≮⇒≥ λ lt → ℕP.<-irrefl refl
    (subst₂ _<_ total (trans (+-suc E E) (sym q≡)) (ℕP.+-mono-<-≤ lt ns-upper))

  absent : ∀ {x} (L : List (Fin q)) → ¬ Any (x ≡_) L → All (x ≢_) L
  absent [] _ = []
  absent (y ∷ L) h = (λ e → h (here e)) ∷ absent L (λ a → h (there a))

  pow-zero : ∀ n → 1 ≤ n → pow n 0# ≡ 0#
  pow-zero (suc n) _ = zeroˡ _

  ps-pos : ∀ a → a ∈ ps → Pos a
  ps-pos a a∈ = proj₂ (∈-filter⁻ Pos? {xs = xs} a∈)

  decide-square : ∀ x → pow E x ≡ 1# → Dec (Any (x ≡_) (map sq ps)) → ∃ λ a → a ≢ 0# × a * a ≡ x
  decide-square x p (yes mem) with ∈-map⁻ sq mem
  ... | a , a∈ , x≡ = a , pos≢0 (ps-pos a a∈) , sym x≡
  decide-square x p (no ∉) = ⊥-elim (ℕP.<-irrefl refl (ℕP.≤-trans
    (subst (λ n → suc n ≤ E) (length-map sq ps) (Dom.roots-bound (x ∷ map sq ps) (diff-degree E 0 E≥1)
      (absent (map sq ps) ∉ ∷ ps-distinct) (g-root x p ∷ ps-roots)))
    ps-lower))

-- Every x with x^E = 1 is a nonzero square.
square-of-power-one : ∀ x → pow E x ≡ 1# → ∃ λ a → a ≢ 0# × a * a ≡ x
square-of-power-one x p = decide-square x p (any? (x ≟_) (map sq ps))

-- Euler's criterion: x is a nonzero square iff x^E = 1.
square-iff-power-one : ∀ x → (∃ λ a → a ≢ 0# × a * a ≡ x) → pow E x ≡ 1#
square-iff-power-one x (a , a≢0 , refl) = square-power a a≢0

-- A nonzero nonsquare has x^E = −1.
nonsquare-power : ∀ x → x ≢ 0# → (∀ a → a * a ≢ x) → pow E x ≡ - 1#
nonsquare-power x x≢0 ns with power-dichotomy x x≢0
... | inj₂ m = m
... | inj₁ p with square-of-power-one x p
...   | a , _ , e = ⊥-elim (ns a e)
