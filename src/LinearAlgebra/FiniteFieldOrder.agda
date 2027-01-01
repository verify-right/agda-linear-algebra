{-# OPTIONS --safe --without-K #-}
-- Multiplicative orders of the nonzero elements of a finite field.
--
-- For d ≥ 1, `Ord x d` says that d is the multiplicative order of x: x^d = 1, and no smaller
-- positive exponent gives 1. Fermat's little theorem gives existence with d ≤ |U| for a unit list
-- U (`ord-exists`). The order is unique (`ord-unique`), and it divides every exponent m with
-- x^m = 1 (`pow-divides`). Conversely d ∣ m gives x^m = 1 (`pow-mult`).
--
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Chapter 2 (orders of the
--   elements of F_q^×); S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter VI, §2.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Binary.Definitions using (DecidableEquality; tri<; tri≈; tri>)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)

module LinearAlgebra.FiniteFieldOrder {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable.Core using (_×?_; _→?_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s; _+_; _*_)
import Data.Nat.Properties as ℕP
import Data.Nat.DivMod as DM
open import Data.Nat.DivMod using (_%_; _/_)
open import Data.Nat.Base using (≢-nonZero; NonZero)
open import Data.Nat.Divisibility using (_∣_; m%n≡0⇒n∣m)
open import Data.List.Base using (List; _∷_; []; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Membership.Propositional using (_∈_)

open import LinearAlgebra.FiniteFieldUnits isField _≟_ inverse nontrivial
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField })
  using (*-identityˡ; *-identityʳ; zeroʳ; semiring)
open import Algebra.Properties.Semiring.Exp semiring using (_^_; ^-homo-*)

-- The multiplicative order of x is d.
Ord : A → ℕ → Set
Ord x d = (0 < d) × (x ^ d ≡ 𝟙) × ((e : ℕ) → e < d → x ^ e ≡ 𝟙 → e ≡ 0)

-- A positive natural number is nonzero.
≢0 : ∀ {d} → 0 < d → d ≢ 0
≢0 d>0 d≡0 = ℕP.<⇒≢ d>0 (sym d≡0)

-- A natural number ≠ 0 is positive.
pos : ∀ {e} → e ≢ 0 → 0 < e
pos {zero} e≢0 = ⊥-elim (e≢0 refl)
pos {suc e} _ = s≤s z≤n

-- e < suc k gives e < k or e ≡ k.
below-suc : ∀ {e k} → e < suc k → (e < k) ⊎ (e ≡ k)
below-suc {e} {k} e<sk with e ℕP.≟ k
... | yes e≡k = inj₂ e≡k
... | no e≢k = inj₁ (ℕP.≤∧≢⇒< (ℕP.≤-pred e<sk) e≢k)

-- Bounded universal quantification is decidable.
all-below : (P : ℕ → Set) → (∀ e → Dec (P e)) → ∀ d → Dec ((e : ℕ) → e < d → P e)
all-below P P? zero = yes (λ _ ())
all-below P P? (suc d) with all-below P P? d | P? d
... | no ¬all | _ = no (λ f → ¬all (λ e e<d → f e (ℕP.≤-trans e<d (ℕP.n≤1+n d))))
... | yes _ | no ¬pd = no (λ f → ¬pd (f d (ℕP.n<1+n d)))
... | yes all | yes pd = yes (λ e e<sd → at e (below-suc e<sd))
  where
  at : ∀ e → (e < d) ⊎ (e ≡ d) → P e
  at e (inj₁ e<d) = all e e<d
  at e (inj₂ refl) = pd

-- "x^e = 1 implies e = 0" is decidable.
pow-min? : ∀ x e → Dec (x ^ e ≡ 𝟙 → e ≡ zero)
pow-min? x e with (x ^ e) ≟ 𝟙
... | no ¬p = yes (λ p → ⊥-elim (¬p p))
... | yes p with ℕP._≟_ e zero
...   | yes e≡0 = yes (λ _ → e≡0)
...   | no e≢0 = no (λ f → e≢0 (f p))

ord? : ∀ x d → Dec (Ord x d)
ord? x d = (ℕP._<?_ zero d) ×? ((x ^ d) ≟ 𝟙) ×? all-below (λ e → x ^ e ≡ 𝟙 → e ≡ zero) (pow-min? x) d

ord-unique : ∀ {x d d′} → Ord x d → Ord x d′ → d ≡ d′
ord-unique {x} {d} {d′} (d>0 , xd , min) (d′>0 , xd′ , min′) with ℕP.<-cmp d d′
... | tri< d<d′ _ _ = ⊥-elim (≢0 d>0 (min′ d d<d′ xd))
... | tri≈ _ d≡d′ _ = d≡d′
... | tri> _ _ d′<d = ⊥-elim (≢0 d′>0 (min d′ d′<d xd′))

-- Least witness of a decidable predicate Q that holds at n.
step-none : {Q : ℕ → Set} {k : ℕ} → ((e : ℕ) → e < k → ¬ Q e) → ¬ Q k → (e : ℕ) → e < suc k → ¬ Q e
step-none none ¬Qk e e<sk with below-suc e<sk
... | inj₁ e<k = none e e<k
... | inj₂ refl = ¬Qk

least : (Q : ℕ → Set) → (∀ k → Dec (Q k)) → ∀ n → Q n →
        Σ ℕ (λ d → Q d × ((e : ℕ) → e < d → ¬ Q e))
least Q Q? n Qn = fallback (search (suc n))
  where
  search : (k : ℕ) → (Σ ℕ (λ d → Q d × ((e : ℕ) → e < d → ¬ Q e)))
           ⊎ ((e : ℕ) → e < k → ¬ Q e)
  search zero = inj₂ (λ _ ())
  search (suc k) with search k
  ... | inj₁ found = inj₁ found
  ... | inj₂ none with Q? k
  ...   | yes Qk = inj₁ (k , Qk , none)
  ...   | no ¬Qk = inj₂ (step-none none ¬Qk)
  fallback : (Σ ℕ (λ d → Q d × ((e : ℕ) → e < d → ¬ Q e)))
           ⊎ ((e : ℕ) → e < suc n → ¬ Q e) → Σ ℕ (λ d → Q d × ((e : ℕ) → e < d → ¬ Q e))
  fallback (inj₁ found) = found
  fallback (inj₂ none) = ⊥-elim (none n (ℕP.n<1+n n) Qn)

Pow1 : A → ℕ → Set
Pow1 x k = (0 < k) × (x ^ k ≡ 𝟙)

Pow1? : ∀ x k → Dec (Pow1 x k)
Pow1? x k = (ℕP._<?_ zero k) ×? ((x ^ k) ≟ 𝟙)

-- A unit list is nonempty, because 𝟙 is a nonzero element.
nonempty : ∀ {V : List A} {x} → x ∈ V → 0 < length V
nonempty {(_ ∷ _)} _ = s≤s z≤n
nonempty {[]} ()

-- Existence of the order, bounded by |U|, from Fermat's little theorem.
ord-exists : ∀ {U} → UnitList U → ∀ {x} → x ≢ 𝟘 → Σ ℕ (λ d → (d ≤ length U) × Ord x d)
ord-exists {U} units {x} x≢0 = bounded (least (Pow1 x) (Pow1? x) (length U) (nonempty (UnitList.complete units nontrivial) , fermat units x≢0))
  where
  bounded : Σ ℕ (λ d → Pow1 x d × ((e : ℕ) → e < d → ¬ Pow1 x e)) → Σ ℕ (λ d → (d ≤ length U) × Ord x d)
  bounded (d , (d>0 , xd) , min) = d , (ℕP.≮⇒≥ (λ lt → min (length U) lt (nonempty (UnitList.complete units nontrivial) , fermat units x≢0))
                                    , (d>0 , xd , least-min))
    where
    least-min : (e : ℕ) → e < d → x ^ e ≡ 𝟙 → e ≡ 0
    least-min e e<d xe with e ℕP.≟ zero
    ... | yes e≡0 = e≡0
    ... | no e≢0 = ⊥-elim (min e e<d (pos e≢0 , xe))

-- x^(d q) = 1 when x^d = 1.
pow-mult : ∀ {x d} → x ^ d ≡ 𝟙 → ∀ q → x ^ (d * q) ≡ 𝟙
pow-mult {x} {d} xd zero = trans (cong (x ^_) (ℕP.*-zeroʳ d)) refl
pow-mult {x} {d} xd (suc q) = trans (cong (x ^_) (ℕP.*-suc d q)) (trans (^-homo-* x d (d * q)) step)
  where
  pq : x ^ (d * q) ≡ 𝟙
  pq = pow-mult {x} {d} xd q
  step : (x ^ d) ⊗ (x ^ (d * q)) ≡ 𝟙
  step = trans (cong₂ _⊗_ xd pq) (*-identityˡ 𝟙)

-- x^m = 1 forces the order to divide m.
pow-divides : ∀ {x d m} → Ord x d → x ^ m ≡ 𝟙 → d ∣ m
pow-divides {x} {d} {m} (d>0 , xd , min) xm = m%n≡0⇒n∣m m d {{≢-nonZero (≢0 d>0)}} r≡0
  where
  dnz : NonZero d
  dnz = ≢-nonZero (≢0 d>0)
  r : ℕ
  r = _%_ m d {{dnz}}
  q : ℕ
  q = _/_ m d {{dnz}}
  eqm : m ≡ r + d * q
  eqm = trans (DM.m≡m%n+[m/n]*n m d {{≢-nonZero (≢0 d>0)}}) (cong (r +_) (ℕP.*-comm q d))
  xr : x ^ r ≡ 𝟙
  xr = trans (sym (*-identityʳ (x ^ r))) (trans (cong ((x ^ r) ⊗_) (sym (pow-mult {x} {d} xd q)))
         (trans (sym (^-homo-* x r (d * q))) (trans (cong (x ^_) (sym eqm)) xm)))
  r≡0 : r ≡ 0
  r≡0 = min r (DM.m%n<n m d {{≢-nonZero (≢0 d>0)}}) xr
