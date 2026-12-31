{-# OPTIONS --safe --without-K #-}
-- Dimensions of positive and negative subspaces of a symmetric matrix G over
-- a discrete ordered field. A subspace is given by k spanning vectors, the
-- rows of V; it has dimension k when V is `Independent`. For a signed
-- decomposition G = L·diag(d)·Lᵀ with L invertible:
--   positive-definite-bound  : Q > 0 on the nonzero combinations of V implies k ≤ n₊ d
--   positive-definite-attained : there are n₊ d independent such vectors
--   negative-definite-bound, negative-definite-attained : the same with n₋ d
--   nonpositive-bound        : V independent and Q ≤ 0 on its span imply k ≤ n₋ d + n₀ d
--   nonnegative-bound        : V independent and Q ≥ 0 on its span imply k ≤ n₊ d + n₀ d
--   inertia-one-positive-reverse : n₊ d ≤ 1 and xᵀGx > 0 imply (xᵀGx)(yᵀGy) ≤ (xᵀGy)²
-- So n₊ d is the largest dimension of a positive-definite subspace, and
-- n₊ d ≤ 1 gives the reverse Cauchy–Schwarz inequality.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., Cambridge
-- University Press, 2013, §4.5.
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts)

module Matrix.OrderedInertiaSubspace (K : DiscreteOrderedField) where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as ℕₚ
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using () renaming (_≟_ to _≟ᶠ_)
open import Data.Integer.Base using () renaming (+_ to ℤ+)
open import Data.List.Base using (List; []; _∷_; filter; length; lookup; allFin)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-lookup; ∈-filter⁻)
open import Data.List.Relation.Unary.All as All using (All)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (allFin⁺; filter⁺)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no; ¬?)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open Facts K
open import Matrix.Base (CommutativeRing.semiring commutativeRing) using (sum; sum-cong-≋; I; delta-left)
open import Matrix.OrderedSymmetricFormDiagonal K
open import Matrix.OrderedSignedLDLDecision K using (Mat)
open import Matrix.OrderedSignedLDL K
open import Matrix.OrderedInertia K
open ≡-Reasoning

private
  variable n k : ℕ

PositiveDefiniteOn NegativeDefiniteOn : Mat n → (Fin k → Fin n → Carrier) → Set
PositiveDefiniteOn G V = ∀ c → (∃ λ t → c t ≢ 0#) → 0# < form G (coord V c)
NegativeDefiniteOn G V = ∀ c → (∃ λ t → c t ≢ 0#) → form G (coord V c) < 0#

------------------------------------------------------------------------
-- Negation of the matrix.

private
  dot-neg : (x a : Fin n → Carrier) → dot x (λ i → - a i) ≡ - dot x a
  dot-neg x a = begin
    dot x (λ i → - a i)             ≡⟨ dot-congʳ x (λ i → solve 1 (λ p → :- p := (:- con (ℤ+ 1)) :* p) refl (a i)) ⟩
    dot x (λ i → - 1# * a i)        ≡⟨ dot-comm x (λ i → - 1# * a i) ⟩
    dot (λ i → - 1# * a i) x        ≡⟨ dot-*ˡ (- 1#) a x ⟩
    - 1# * dot a x                  ≡⟨ solve 1 (λ p → (:- con (ℤ+ 1)) :* p := :- p) refl (dot a x) ⟩
    - dot a x                       ≡⟨ cong -_ (dot-comm a x) ⟩
    - dot x a                       ∎

form-negate : (G : Mat n) (x : Fin n → Carrier) → form (negate G) x ≡ - form G x
form-negate G x = trans (dot-congʳ x (λ i → trans (dot-comm (negate G i) x)
    (trans (dot-neg x (G i)) (cong -_ (dot-comm x (G i))))))
  (dot-neg x (λ i → dot (G i) x))

private
  neg-positive : ∀ {a} → a < 0# → 0# < - a
  neg-positive lt le = lt (subst₂ _≤_ neg-0 (neg-neg _) (neg-antimono le))

  neg-negative : ∀ {a} → 0# < - a → a < 0#
  neg-negative lt le = lt (subst (- _ ≤_) neg-0 (neg-antimono le))

  nonneg-neg : ∀ {a} → 0# ≤ a → - a ≤ 0#
  nonneg-neg le = subst (- _ ≤_) neg-0 (neg-antimono le)

------------------------------------------------------------------------
-- Distinct entries of a list without repetitions.

private
  lookup-unique : ∀ {A : Set} {xs : List A} → Unique xs → ∀ i j → lookup xs i ≡ lookup xs j → i ≡ j
  lookup-unique (px ∷ u) fzero fzero e = refl
  lookup-unique (px ∷ u) fzero (fsuc j) e = ⊥-elim (All.lookup px (∈-lookup j) e)
  lookup-unique (px ∷ u) (fsuc i) fzero e = ⊥-elim (All.lookup px (∈-lookup i) (sym e))
  lookup-unique (px ∷ u) (fsuc i) (fsuc j) e = cong fsuc (lookup-unique u i j e)

  I-diagonal : (i : Fin n) → I i i ≡ 1#
  I-diagonal fzero = refl
  I-diagonal (fsuc i) = I-diagonal i

  I-off : (i j : Fin n) → i ≢ j → I i j ≡ 0#
  I-off fzero fzero ne = ⊥-elim (ne refl)
  I-off fzero (fsuc j) ne = refl
  I-off (fsuc i) fzero ne = refl
  I-off (fsuc i) (fsuc j) ne = I-off i j (λ e → ne (cong fsuc e))

------------------------------------------------------------------------

module _ {G : Mat n} (S : Signed G) where
  open Signed S

  positive-definite-bound : (V : Fin k → Fin n → Carrier) → PositiveDefiniteOn G V → k ℕ.≤ n₊ d
  positive-definite-bound {k} V definite with k ℕₚ.≤? n₊ d
  ... | yes le = le
  ... | no gt with solve-conditions L V (positive-indices d) (ℕₚ.≰⇒> gt)
  ...   | c , nonzero , vanish = ⊥-elim (definite c nonzero
          (form-nonpos {L = L} {d} factors (coord V c) (λ j p → vanish (∈-positive-indices d p))))

  nonpositive-bound : (V : Fin k → Fin n → Carrier) → Independent V →
    (∀ c → form G (coord V c) ≤ 0#) → k ℕ.≤ n₋ d ℕ.+ n₀ d
  nonpositive-bound {k} V independent nonpositive with k ℕₚ.≤? n₋ d ℕ.+ n₀ d
  ... | yes le = le
  ... | no gt with solve-conditions L V (other-indices d)
                     (subst (ℕ._< k) (sym others) (ℕₚ.≰⇒> gt))
    where
    others : length (other-indices d) ≡ n₋ d ℕ.+ n₀ d
    others = ℕₚ.+-cancelʳ-≡ (n₊ d) _ _ (trans (length-other d) (trans (sym (counts d))
      (trans (ℕₚ.+-assoc (n₊ d) (n₋ d) (n₀ d)) (ℕₚ.+-comm (n₊ d) _))))
  ...   | c , (t , ct≢0) , vanish = ⊥-elim (form-positive {L = L} {d} factors x
            (λ j ¬p → vanish (∈-other-indices d ¬p))
            (nonzero-entry (coord L x) (λ z → ct≢0 (independent c (coord-reflects-zero S x z) t)))
            (nonpositive c))
    where
    x = coord V c

  private
    index⁺ : Fin (n₊ d) → Fin n
    index⁺ = lookup (positive-indices d)

    index⁺-injective : ∀ i j → index⁺ i ≡ index⁺ j → i ≡ j
    index⁺-injective = lookup-unique (filter⁺ (λ j → 0# <? d j) (allFin⁺ n))

    index⁺-positive : ∀ i → 0# < d (index⁺ i)
    index⁺-positive i = proj₂ (∈-filter⁻ (λ j → 0# <? d j) {xs = allFin n} (∈-lookup i))

  -- The rows of M = L⁻¹ with positive weight.
  positive-basis : Fin (n₊ d) → Fin n → Carrier
  positive-basis i = M (index⁺ i)

  private
    coordinates : ∀ c j → coord L (coord positive-basis c) j ≡ dot c (λ t → I (index⁺ t) j)
    coordinates c j = trans (dot-assoc c positive-basis (λ i → L i j))
      (dot-congʳ c (λ t → left-inverse (index⁺ t) j))

    at-index : ∀ c t → coord L (coord positive-basis c) (index⁺ t) ≡ c t
    at-index c t = begin
      coord L (coord positive-basis c) (index⁺ t)  ≡⟨ coordinates c (index⁺ t) ⟩
      dot c (λ s → I (index⁺ s) (index⁺ t))        ≡⟨ dot-congʳ c delta ⟩
      dot c (λ s → I t s)                          ≡⟨ dot-comm c (I t) ⟩
      dot (I t) c                                  ≡⟨ delta-left t c ⟩
      c t                                          ∎
      where
      delta : ∀ s → I (index⁺ s) (index⁺ t) ≡ I t s
      delta s with s ≟ᶠ t
      ... | yes refl = trans (I-diagonal (index⁺ s)) (sym (I-diagonal s))
      ... | no ne = trans (I-off _ _ (λ e → ne (index⁺-injective s t e))) (sym (I-off t s (λ e → ne (sym e))))

  positive-basis-definite : PositiveDefiniteOn G positive-basis
  positive-basis-definite c (t , ct≢0) = form-positive {L = L} {d} factors x vanish
    (index⁺ t , λ e → ct≢0 (trans (sym (at-index c t)) e))
    where
    x = coord positive-basis c
    vanish : ∀ j → ¬ 0# < d j → coord L x j ≡ 0#
    vanish j ¬p = trans (coordinates c j) (trans (dot-congʳ c (λ s → I-off (index⁺ s) j
        (λ e → ¬p (subst (λ i → 0# < d i) e (index⁺-positive s)))))
      (trans (dot-comm c (λ _ → 0#)) (dot-*ˡ-zero c)))
      where
      dot-*ˡ-zero : ∀ {m} (a : Fin m → Carrier) → dot (λ _ → 0#) a ≡ 0#
      dot-*ˡ-zero a = trans (dot-congˡ a (λ i → sym (zeroˡ 0#))) (trans (dot-*ˡ 0# (λ _ → 0#) a) (zeroˡ _))

  positive-basis-independent : Independent positive-basis
  positive-basis-independent c zero-combination t = trans (sym (at-index c t))
    (trans (dot-congˡ (λ i → L i (index⁺ t)) zero-combination)
      (trans (dot-congˡ (λ i → L i (index⁺ t)) (λ i → sym (zeroˡ 0#)))
        (trans (dot-*ˡ 0# (λ _ → 0#) (λ i → L i (index⁺ t))) (zeroˡ _))))

  -- n₊ d is the largest dimension of a positive-definite subspace.
  positive-definite-attained :
    ∃ λ (V : Fin (n₊ d) → Fin n → Carrier) → Independent V × PositiveDefiniteOn G V
  positive-definite-attained = positive-basis , positive-basis-independent , positive-basis-definite

------------------------------------------------------------------------
-- The negative and nonnegative statements are the above for −G.

module _ {G : Mat n} (S : Signed G) where
  open Signed S

  negative-definite-bound : (V : Fin k → Fin n → Carrier) → NegativeDefiniteOn G V → k ℕ.≤ n₋ d
  negative-definite-bound V definite = subst (_ ℕ.≤_) (sym (n₋-negated d))
    (positive-definite-bound (negated S) V (λ c nonzero →
      subst (0# <_) (sym (form-negate G (coord V c))) (neg-positive (definite c nonzero))))

  negative-definite-attained :
    ∃ λ (V : Fin (n₋ d) → Fin n → Carrier) → Independent V × NegativeDefiniteOn G V
  negative-definite-attained =
    subst (λ r → ∃ λ (V : Fin r → Fin n → Carrier) → Independent V × NegativeDefiniteOn G V)
      (sym (n₋-negated d)) witness
    where
    witness : ∃ λ (V : Fin (n₊ (λ j → - d j)) → Fin n → Carrier) → Independent V × NegativeDefiniteOn G V
    witness with positive-definite-attained (negated S)
    ... | V , independent , definite = V , independent , λ c nonzero →
      neg-negative (subst (0# <_) (form-negate G (coord V c)) (definite c nonzero))

  nonnegative-bound : (V : Fin k → Fin n → Carrier) → Independent V →
    (∀ c → 0# ≤ form G (coord V c)) → k ℕ.≤ n₊ d ℕ.+ n₀ d
  nonnegative-bound {k} V independent nonnegative = subst (k ℕ.≤_) (cong₂ ℕ._+_ negative zeros)
    (nonpositive-bound (negated S) V independent (λ c →
      subst (_≤ 0#) (sym (form-negate G (coord V c))) (nonneg-neg (nonnegative c))))
    where
    d⁻ = λ j → - d j
    negative : n₋ d⁻ ≡ n₊ d
    negative = trans (n₋-negated d⁻) (cong length (filter-cong (λ j → neg-neg (d j)) (allFin n)))
      where
      filter-cong : ∀ {f g : Fin n → Carrier} → (∀ j → f j ≡ g j) → ∀ js →
        filter (λ j → 0# <? f j) js ≡ filter (λ j → 0# <? g j) js
      filter-cong e [] = refl
      filter-cong {f} {g} e (j ∷ js) with 0# <? f j | 0# <? g j
      ... | yes _ | yes _ = cong (j ∷_) (filter-cong e js)
      ... | no _ | no _ = filter-cong e js
      ... | yes p | no ¬q = ⊥-elim (¬q (subst (0# <_) (e j) p))
      ... | no ¬p | yes q = ⊥-elim (¬p (subst (0# <_) (sym (e j)) q))
    zeros : n₀ d⁻ ≡ n₀ d
    zeros = ℕₚ.+-cancelˡ-≡ (n₊ d⁻ ℕ.+ n₋ d⁻) _ _ (trans (counts d⁻) (sym (trans
      (cong (ℕ._+ n₀ d) (trans (cong₂ ℕ._+_ (sym (n₋-negated d)) negative) (ℕₚ.+-comm (n₋ d) (n₊ d))))
      (counts d))))

------------------------------------------------------------------------
-- One positive direction.

inertia-one-positive-reverse : {G : Mat n} (s : Symmetric G) (S : Signed G) → n₊ (Signed.d S) ℕ.≤ 1 →
  ∀ x y → 0# < form G x → form G x * form G y ≤ bil G x y * bil G x y
inertia-one-positive-reverse {n} {G} s S one = F.no-positive-plane-reverse none
  where
  module F = MatrixForm G s
  none : ∀ x y → ¬ F.PositivePlane x y
  none x y plane = ℕₚ.<⇒≱ (s≤s (s≤s z≤n)) (ℕₚ.≤-trans (positive-definite-bound S V definite) one)
    where
    V : Fin 2 → Fin n → Carrier
    V fzero = x
    V (fsuc _) = y
    definite : PositiveDefiniteOn G V
    definite c (t , ct≢0) = subst (λ v → 0# < v) (sym same)
      (plane (c fzero) (c (fsuc fzero)) (λ (a , b) → ct≢0 (zero-entry t a b)))
      where
      zero-entry : ∀ t → c fzero ≡ 0# → c (fsuc fzero) ≡ 0# → c t ≡ 0#
      zero-entry fzero a b = a
      zero-entry (fsuc fzero) a b = b
      entries : ∀ i → coord V c i ≡ F.comb (c fzero) x (c (fsuc fzero)) y i
      entries i = cong (c fzero * x i +_) (+-identityʳ (c (fsuc fzero) * y i))
      same : form G (coord V c) ≡ F.Q (F.comb (c fzero) x (c (fsuc fzero)) y)
      same = trans (dot-congˡ (λ i → dot (G i) (coord V c)) entries)
        (dot-congʳ (F.comb (c fzero) x (c (fsuc fzero)) y) (λ i → dot-congʳ (G i) entries))
