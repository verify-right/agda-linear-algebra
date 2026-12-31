{-# OPTIONS --safe --without-K #-}
-- A divisor of X^N − X in a finite field K with N elements has a root in K.
--
-- Let K be a field whose elements are listed without repetition by `elems` (length N), and let g be
-- a polynomial of degree N vanishing at every element of K. Let p divide g and have degree m ≥ 1.
-- Then p has a root in K.
--
-- Proof, by contradiction on the finite list of elements:
--   * If p(a) ≠ 0 then p and X − a are coprime: p = e·(X − a) + p(a) (`Roots.factor`), and
--     p(a)⁻¹·p − p(a)⁻¹·e·(X − a) = 1 (`cop-nonroot`).
--   * Coprimality passes to the product P = ∏_{a∈K} (X − a) (`cop-prod`).
--   * P divides g: distinct X − a are coprime (`lin-cop`) and each divides g (`prod-divides`).
--   * If no element is a root, p·P divides g (`coprime-divides`), but deg(p·P) = m + N > N
--     (`degree-∣`). Contradiction.
-- Every step is a Bézout identity or a degree count; the argument needs no algebraic closure,
-- splitting field or factorisation of p.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Chapter 2 (the roots of
--   X^q − X in a finite field). Lang, Algebra, rev. 3rd ed., GTM 211, 2002, Chapter IV, §1 (roots of a
--   polynomial over a field; the bound on their number is `Algebra.Polynomial.Roots.multiplicity-bound`).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; s≤s)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Empty using (⊥-elim)

module LinearAlgebra.FiniteFieldRoots {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Coprime isField
  using (Cop; lin; cop-mul; cop-sym; cop-one; lin-cop; coprime-divides)
import Algebra.Polynomial.Roots isField _≟_ as R
import Algebra.Polynomial.Degree isField _≟_ as Deg
import Algebra.Polynomial.DegreeBound isField as DB
module DBD = DB.Decidable _≟_
open DBD.Field inverse using (integral; degree-∣)
open Deg.Domain integral using (degree-*)
import Polynomial.IntegerSolver polyRing as P
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField }) using (zeroʳ)
private
  ring-assoc = IsCommutativeRing.+-assoc isField
  ring-idˡ = IsCommutativeRing.+-identityˡ isField
  ring-idʳ = IsCommutativeRing.+-identityʳ isField
  ring-invˡ = IsCommutativeRing.-‿inverseˡ isField
open import Data.List.Membership.Propositional using (_∈_)

------------------------------------------------------------------------
-- Products of linear factors over a list of points.

prod : List A → Poly
prod [] = const 𝟙
prod (a ∷ L) = lin a *ₚ prod L

lin-degree : ∀ a → Deg.Degree (lin a) 1
lin-degree a = Deg.degree-at nontrivial (λ { zero () ; (suc zero) (s≤s ()) ; (suc (suc n)) _ → refl })

prod-degree : ∀ L → Deg.Degree (prod L) (length L)
prod-degree [] = Deg.degree-at nontrivial (λ { zero () ; (suc n) _ → refl })
prod-degree (a ∷ L) = degree-* (lin-degree a) (prod-degree L)

------------------------------------------------------------------------
-- Coprimality with linear factors.

-- A value of p at a non-root gives a Bézout identity with X − a.
cop-nonroot : ∀ p a → eval p a ≢ 𝟘 → Cop p (lin a)
cop-nonroot p a c≢0 = u , v , ≈-trans step1 (≈-trans ring-step bez-const)
  where
  c = eval p a
  ε = proj₁ (inverse c c≢0)
  cε = proj₂ (inverse c c≢0)
  e = R.quot a p
  h : p ≈ₚ e *ₚ lin a +ₚ const c
  h = R.factor a p
  u = const ε
  v = -ₚ (u *ₚ e)
  step1 : u *ₚ p +ₚ v *ₚ lin a ≈ₚ u *ₚ (e *ₚ lin a +ₚ const c) +ₚ v *ₚ lin a
  step1 = +-cong (*-congʳ u h) ≈-refl
  ring-step : u *ₚ (e *ₚ lin a +ₚ const c) +ₚ v *ₚ lin a ≈ₚ u *ₚ const c
  ring-step = P.solve 4 (λ u e L C → u P.:* (e P.:* L P.:+ C) P.:+ (P.:- (u P.:* e)) P.:* L P.:= u P.:* C)
    ≈-refl u e (lin a) (const c)
  bez-const : u *ₚ const c ≈ₚ const 𝟙
  bez-const = ≈-trans (*-const (const ε) c) (coeffs go)
    where
    go : ∀ n → coeff (c · const ε) n ≡ coeff (const 𝟙) n
    go zero = trans (coeff-· c (const ε) zero) cε
    go (suc n) = trans (coeff-· c (const ε) (suc n)) (zeroʳ c)

cop-prod : ∀ p L → All (λ a → eval p a ≢ 𝟘) L → Cop p (prod L)
cop-prod p [] _ = cop-sym (cop-one p)
cop-prod p (a ∷ L) (na ∷ nL) =
  cop-sym (cop-mul (cop-sym (cop-nonroot p a na)) (cop-sym (cop-prod p L nL)))

------------------------------------------------------------------------
-- Distinct linear factors are coprime, and the product of all of them divides g.

-- b ⊕ (−a) = 0 forces a = b.
diff-zero : ∀ a b → b ⊕ (⊖ a) ≡ 𝟘 → a ≡ b
diff-zero a b h = trans (sym (ring-idˡ a))
  (trans (cong (_⊕ a) (sym h))
  (trans (ring-assoc b (⊖ a) a)
  (trans (cong (b ⊕_) (ring-invˡ a))
  (ring-idʳ b))))

cop-lin-prod : ∀ a L → All (λ b → a ≢ b) L → Cop (lin a) (prod L)
cop-lin-prod a [] _ = cop-sym (cop-one (lin a))
cop-lin-prod a (b ∷ L) (na ∷ nL) =
  cop-sym (cop-mul (cop-sym (lin-cop a b ε h)) (cop-sym (cop-lin-prod a L nL)))
  where
  nz : (b ⊕ (⊖ a)) ≢ 𝟘
  nz z = na (diff-zero a b z)
  ε = proj₁ (inverse (b ⊕ (⊖ a)) nz)
  h = proj₂ (inverse (b ⊕ (⊖ a)) nz)

prod-divides : ∀ g → (∀ a → eval g a ≡ 𝟘) → ∀ L → AllPairs _≢_ L → prod L ∣ g
prod-divides g _ [] _ = divides g (≈-sym (*-identityʳ g))
prod-divides g root (a ∷ L) (na ∷ pL) =
  coprime-divides (cop-lin-prod a L na) (R.root-factor a g (root a)) (prod-divides g root L pL)

------------------------------------------------------------------------
-- The root theorem.

-- Every element of a list gives a Σ-witness, and membership transports root facts.
find : ∀ {P : A → Set} {xs} → Any P xs → Σ A P
find (here px) = _ , px
find (there t) = find t

any-of : ∀ (p : Poly) {a} {xs} → Any (a ≡_) xs → eval p a ≡ 𝟘 → Any (λ x → eval p x ≡ 𝟘) xs
any-of p (here refl) r = here r
any-of p (there t) r = there (any-of p t r)

all-nonroot : ∀ (p : Poly) xs → (∀ a → eval p a ≢ 𝟘) → All (λ a → eval p a ≢ 𝟘) xs
all-nonroot p [] _ = []
all-nonroot p (x ∷ xs) f = f x ∷ all-nonroot p xs f

-- Decidability of "some element of the list satisfies P".
dec-any : ∀ {P : A → Set} xs → (∀ x → Dec (P x)) → Dec (Any P xs)
dec-any [] _ = no (λ ())
dec-any (x ∷ xs) d with d x
... | yes px = yes (here px)
... | no ¬px with dec-any xs d
...   | yes t = yes (there t)
...   | no ¬t = no (λ { (here px) → ¬px px ; (there t) → ¬t t })

-- The contradiction when no element is a root: deg(p·P) = m + N ≤ N with m ≥ 1.
root-exists : ∀ {g p m} (elems : List A) → AllPairs _≢_ elems → (∀ a → a ∈ elems) →
  (∀ a → eval g a ≡ 𝟘) → Deg.Degree g (length elems) → p ∣ g → Deg.Degree p m → 1 ≤ m →
  Σ A (λ a → eval p a ≡ 𝟘)
root-exists {g} {p} {m} elems distinct mem groot degg pg degp m≥1 with dec-any elems (λ x → eval p x ≟ 𝟘)
... | yes anyp = find anyp
... | no ¬anyp = ⊥-elim (ℕP.n≮n N (ℕP.≤-trans (ℕP.+-monoˡ-≤ N m≥1) le))
  where
  N = length elems
  nonroots : ∀ a → eval p a ≢ 𝟘
  nonroots a r = ¬anyp (any-of p (mem a) r)
  pP∣g : (p *ₚ prod elems) ∣ g
  pP∣g = coprime-divides (cop-prod p elems (all-nonroot p elems nonroots)) pg
           (prod-divides g groot elems distinct)
  dP : Deg.Degree (p *ₚ prod elems) (m ℕ.+ N)
  dP = degree-* degp (prod-degree elems)
  le : m ℕ.+ N ≤ N
  le = degree-∣ dP degg pP∣g
