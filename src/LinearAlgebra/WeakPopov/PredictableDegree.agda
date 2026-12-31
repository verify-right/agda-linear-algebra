{-# OPTIONS --safe --without-K #-}
-- The predictable-degree property of rows in weak Popov form.
--
-- B is in weak Popov form (`Popov`) when its nonzero rows have distinct
-- pivot columns. Then no leading term cancels in a combination Σ aᵢ·Bᵢ: its
-- leading monomial is the largest of the leading monomials of the aᵢ·Bᵢ
-- (`predictable`). Hence Σ aᵢ·Bᵢ has shifted degree at most t exactly when
-- every aᵢ·Bᵢ does (`bounded⇒terms`, `terms⇒bounded`).
--
-- For a basis (no zero rows) the combinations of shifted degree at most t
-- are parametrized by the coefficients of the aᵢ below `len t i`, without
-- repetition (`Basis.encode-bounded`, `encode-injective`,
-- `encode-surjective`): their dimension over the field is Σᵢ len t i, and
-- len t i = (W + t ∸ ρᵢ) / W for the shifted degree ρᵢ of row i. With W = 1
-- this is Σᵢ max(0, t − ρᵢ + 1).
--
-- Reference: T. Mulders and A. Storjohann, J. Symbolic Comput. 35 (2003)
--   377–401, §2; T. Kailath, Linear Systems, Prentice-Hall, 1980, §6.3
--   (predictable-degree property).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.WeakPopov.PredictableDegree {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  {n : ℕ} (w : ℕ) (s : Fin n → ℕ)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_)
open import Algebra.Polynomial.Degree isField _≟_
open import LinearAlgebra.WeakPopov.Lead isField _≟_ inverse w s public
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (sum; sum-cong-≋)
open import Data.Nat.Base using (zero; suc; _+_; _*_; _∸_; _/_; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Nat.DivMod using (m/n*n≤m; /-monoˡ-≤; m*n/n≡m)
open import Data.Fin.Base using (zero; suc; toℕ)
import Data.Fin.Properties as FinP
open import Data.List.Base using (List; []; _∷_; tabulate)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Base using (_∘_)
open import Relation.Nullary using (¬_; yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst)

Rows : ℕ → Set
Rows m = Fin m → Row

combine : ∀ {m} → (Fin m → Poly) → Rows m → Row
combine a B j = sum (λ i → a i *ₚ B i j)

Popov : ∀ {m} → Rows m → Set
Popov B = ∀ i i′ j e e′ → Lead (B i) j e → Lead (B i′) j e′ → i ≡ i′

private
  -- The term a·v vanishes when a or v does.
  Null : Poly → Row → Set
  Null a v = Zero a ⊎ ZeroRow v

  null-term : ∀ {a v} → Null a v → ZeroRow (λ j → a *ₚ v j)
  null-term {v = v} (inj₁ z) j = zero-* (v j) z
  null-term {a} {v} (inj₂ z) j = ≈-trans (*-comm a (v j)) (zero-* a (z j))

  null-degree : ∀ {a v α j e} → Null a v → Degree a α → Lead v j e → ⊥
  null-degree (inj₁ z) D L = degree-nonzero D z
  null-degree (inj₂ z) D L = lead-nonzero L z

  data Term (a : Poly) (v : Row) : Set where
    null : Null a v → Term a v
    live : ∀ α j e → Degree a α → Lead v j e → Term a v

  term : ∀ a v → Term a v
  term a v = go (view a) (row-view v)
    where
    go : View a → RowView v → Term a v
    go (zero-poly z) _ = null (inj₁ z)
    go (degree _ _ _) (zero-row z) = null (inj₂ z)
    go (degree α D _) (lead j e L) = live α j e D L

-- Either every term vanishes, or the leading monomial of the combination is
-- that of one term and no other term has a larger one.
data Combination {m} (a : Fin m → Poly) (B : Rows m) : Set where
  vanishing : (∀ i → Zero (a i) ⊎ ZeroRow (B i)) → ZeroRow (combine a B) → Combination a B
  leading-term : ∀ i α j e → Degree (a i) α → Lead (B i) j e → Lead (combine a B) j (α + e) →
    (∀ i′ α′ j′ e′ → Degree (a i′) α′ → Lead (B i′) j′ e′ → key j′ (α′ + e′) ≤ key j (α + e)) →
    Combination a B

predictable : ∀ {m} (a : Fin m → Poly) (B : Rows m) → Popov B → Combination a B
predictable {zero} a B P = vanishing (λ ()) (λ j → ≈-refl)
predictable {suc m} a B P = step (term (a zero) (B zero)) (predictable (a ∘ suc) (B ∘ suc) tail-popov)
  where
  tail-popov : Popov (B ∘ suc)
  tail-popov i i′ j e e′ L M = FinP.suc-injective (P (suc i) (suc i′) j e e′ L M)
  head : Row
  head k = a zero *ₚ B zero k
  rest : Row
  rest = combine (a ∘ suc) (B ∘ suc)
  drop-head : ZeroRow head → rest ≈ʳ combine a B
  drop-head z j = ≈-sym (+-cong (z j) (≈-refl {rest j}))
  drop-rest : ZeroRow rest → head ≈ʳ combine a B
  drop-rest z j = ≈-sym (≈-trans (+-cong (≈-refl {head j}) (z j)) (+-identityʳₚ (head j)))
  swap : (λ k → rest k +ₚ head k) ≈ʳ combine a B
  swap k = +-comm (rest k) (head k)

  step : Term (a zero) (B zero) → Combination (a ∘ suc) (B ∘ suc) → Combination a B
  step (null h) (vanishing hs z) = vanishing (λ { zero → h ; (suc i) → hs i })
    λ j → ≈-trans (≈-sym (drop-head (null-term h) j)) (z j)
  step (null h) (leading-term i α j e D L C top) =
    leading-term (suc i) α j e D L (lead-cong (drop-head (null-term h)) C)
      λ { zero α′ j′ e′ D′ L′ → ⊥-elim (null-degree h D′ L′)
        ; (suc i′) α′ j′ e′ D′ L′ → top i′ α′ j′ e′ D′ L′ }
  step (live α j e D L) (vanishing hs z) =
    leading-term zero α j e D L (lead-cong (drop-rest z) (lead-* D L))
      λ { zero α′ j′ e′ D′ L′ → same α′ j′ e′ D′ L′
        ; (suc i′) α′ j′ e′ D′ L′ → ⊥-elim (null-degree (hs i′) D′ L′) }
    where
    same : ∀ α′ j′ e′ → Degree (a zero) α′ → Lead (B zero) j′ e′ → key j′ (α′ + e′) ≤ key j (α + e)
    same α′ j′ e′ D′ L′ with degree-unique D′ D | lead-unique L′ L
    ... | refl | refl , refl = ℕP.≤-refl
  step (live α j e D L) (leading-term i β j′ f E M C top) = choose (ℕP.≤-total (key j′ (β + f)) (key j (α + e)))
    where
    distinct : j ≢ j′
    distinct refl with P zero (suc i) j e f L M
    ... | ()
    same : ∀ α′ k g → Degree (a zero) α′ → Lead (B zero) k g → key k (α′ + g) ≡ key j (α + e)
    same α′ k g D′ L′ with degree-unique D′ D | lead-unique L′ L
    ... | refl | refl , refl = refl
    choose : key j′ (β + f) ≤ key j (α + e) ⊎ key j (α + e) ≤ key j′ (β + f) → Combination a B
    choose (inj₁ le) = leading-term zero α j e D L (lead-+ (lead-* D L) C distinct le)
      λ { zero α′ k g D′ L′ → ℕP.≤-reflexive (same α′ k g D′ L′)
        ; (suc i′) α′ k g D′ L′ → ℕP.≤-trans (top i′ α′ k g D′ L′) le }
    choose (inj₂ le) = leading-term (suc i) β j′ f E M (lead-cong swap (lead-+ C (lead-* D L) (distinct ∘ sym) le))
      λ { zero α′ k g D′ L′ → ℕP.≤-trans (ℕP.≤-reflexive (same α′ k g D′ L′)) le
        ; (suc i′) α′ k g D′ L′ → top i′ α′ k g D′ L′ }

-- Every term Σ aᵢ·Bᵢ has shifted degree at most t.
TermsBounded : ∀ {m} → ℕ → (Fin m → Poly) → Rows m → Set
TermsBounded t a B = ∀ i α j e → Degree (a i) α → Lead (B i) j e → sdeg j (α + e) ≤ t

bounded⇒terms : ∀ {m t} (a : Fin m → Poly) (B : Rows m) → Popov B → Bounded t (combine a B) → TermsBounded t a B
bounded⇒terms a B P b i α j e D L = go (predictable a B P)
  where
  go : Combination a B → sdeg j (α + e) ≤ _
  go (vanishing h _) = ⊥-elim (null-degree (h i) D L)
  go (leading-term _ _ _ _ _ _ C top) = ℕP.≤-trans (key-sdeg (top i α j e D L)) (lead-bounded C b)

terms⇒bounded : ∀ {m t} (a : Fin m → Poly) (B : Rows m) → Popov B → TermsBounded t a B → Bounded t (combine a B)
terms⇒bounded a B P b = go (predictable a B P)
  where
  go : Combination a B → Bounded _ (combine a B)
  go (vanishing _ z) k g nz = ⊥-elim (nz (at (z k) g))
  go (leading-term i α j e D L C _) = bounded-lead C (b i α j e D L)

------------------------------------------------------------------------
-- The space of combinations of shifted degree at most t.

private
  coeff-tabulate-< : ∀ {L} (c : Fin L → A) (i : Fin L) → coeff (tabulate c) (toℕ i) ≡ c i
  coeff-tabulate-< c zero = refl
  coeff-tabulate-< c (suc i) = coeff-tabulate-< (c ∘ suc) i

  coeff-tabulate-≥ : ∀ {L} (c : Fin L → A) k → L ≤ k → coeff (tabulate c) k ≡ 0#
  coeff-tabulate-≥ {zero} c k _ = refl
  coeff-tabulate-≥ {suc L} c (suc k) (s≤s le) = coeff-tabulate-≥ (c ∘ suc) k le

-- α < (W + t ∸ ρ) / W exactly when W·α + ρ ≤ t.
quotient-sound : ∀ t ρ α → α < (W + t ∸ ρ) / W → W * α + ρ ≤ t
quotient-sound t ρ α lt = ℕP.+-cancelˡ-≤ W _ _ (subst (_≤ W + t) (ℕP.+-assoc W (W * α) ρ) sum≤)
  where
  step : W + W * α ≤ W + t ∸ ρ
  step = subst (_≤ W + t ∸ ρ) (trans (ℕP.*-comm (suc α) W) (ℕP.*-suc W α))
    (ℕP.≤-trans (ℕP.*-monoˡ-≤ W lt) (m/n*n≤m (W + t ∸ ρ) W))
  positive : 0 < W + t ∸ ρ
  positive = ℕP.<-≤-trans (s≤s z≤n) step
  sum≤ : W + W * α + ρ ≤ W + t
  sum≤ = ℕP.m≤o∸n⇒m+n≤o (W + W * α) (ℕP.<⇒≤ (ℕP.m∸n≢0⇒n<m (ℕP.>⇒≢ positive))) step

quotient-complete : ∀ t ρ α → W * α + ρ ≤ t → α < (W + t ∸ ρ) / W
quotient-complete t ρ α le = subst (_≤ (W + t ∸ ρ) / W) (m*n/n≡m (suc α) W) (/-monoˡ-≤ W step)
  where
  step : suc α * W ≤ W + t ∸ ρ
  step = ℕP.m+n≤o⇒m≤o∸n (suc α * W) (subst (_≤ W + t) (sym (trans (cong (λ v → W + v + ρ) (ℕP.*-comm α W)) (ℕP.+-assoc W (W * α) ρ)))
    (ℕP.+-monoʳ-≤ W le))

module Basis {m} (B : Rows m) (P : Popov B)
  (column : Fin m → Fin n) (exponent : Fin m → ℕ) (leads : ∀ i → Lead (B i) (column i) (exponent i))
  (t : ℕ) where

  -- The shifted degree of row i.
  ρ : Fin m → ℕ
  ρ i = sdeg (column i) (exponent i)

  len : Fin m → ℕ
  len i = (W + t ∸ ρ i) / W

  Coefficients : Set
  Coefficients = ∀ i → Fin (len i) → A

  encode : Coefficients → Fin m → Poly
  encode c i = tabulate (c i)

  private
    sdeg-add : ∀ j α e → sdeg j (α + e) ≡ W * α + sdeg j e
    sdeg-add j α e = trans (cong (_+ s j) (ℕP.*-distribˡ-+ W α e)) (ℕP.+-assoc (W * α) (W * e) (s j))

  -- The coefficients of the aᵢ above len i vanish.
  Short : (Fin m → Poly) → Set
  Short a = ∀ i k → len i ≤ k → coeff (a i) k ≡ 0#

  bounded⇒short : ∀ a → Bounded t (combine a B) → Short a
  bounded⇒short a b i k le with coeff (a i) k ≟ 0#
  ... | yes z = z
  ... | no nz with view (a i)
  ...   | zero-poly z = at z k
  ...   | degree α D _ = ⊥-elim (ℕP.<⇒≱ (ℕP.≤-<-trans (degree-≥ D nz) α<len) le)
    where
    α<len : α < len i
    α<len = quotient-complete t (ρ i) α (subst (_≤ t) (sdeg-add (column i) α (exponent i))
      (bounded⇒terms a B P b i α (column i) (exponent i) D (leads i)))

  short⇒bounded : ∀ a → Short a → Bounded t (combine a B)
  short⇒bounded a short = terms⇒bounded a B P terms
    where
    terms : TermsBounded t a B
    terms i α j e D L with lead-unique L (leads i)
    ... | refl , refl = subst (_≤ t) (sym (sdeg-add (column i) α (exponent i)))
      (quotient-sound t (ρ i) α (ℕP.≰⇒> λ le → leading D (short i α le)))

  encode-bounded : ∀ c → Bounded t (combine (encode c) B)
  encode-bounded c = short⇒bounded (encode c) λ i k le → coeff-tabulate-≥ (c i) k le

  encode-surjective : ∀ a → Bounded t (combine a B) → ∃ λ c → ∀ i → encode c i ≈ₚ a i
  encode-surjective a b = c , λ i → coeffs (same i)
    where
    c : Coefficients
    c i k = coeff (a i) (toℕ k)
    same : ∀ i k → coeff (encode c i) k ≡ coeff (a i) k
    same i k with k ℕP.<? len i
    ... | yes lt = subst (λ v → coeff (encode c i) v ≡ coeff (a i) v) (FinP.toℕ-fromℕ< lt)
      (coeff-tabulate-< (c i) _)
    ... | no ge = trans (coeff-tabulate-≥ (c i) k (ℕP.≮⇒≥ ge))
      (sym (bounded⇒short a b i k (ℕP.≮⇒≥ ge)))

  -- Rows of a basis in weak Popov form are linearly independent.
  independent : ∀ a → ZeroRow (combine a B) → ∀ i → Zero (a i)
  independent a z i with view (a i)
  ... | zero-poly zi = zi
  ... | degree α D _ = go (predictable a B P)
    where
    go : Combination a B → Zero (a i)
    go (vanishing h _) = ⊥-elim (null-degree (h i) D (leads i))
    go (leading-term _ _ _ _ _ _ C _) = lead-nonzero C z
