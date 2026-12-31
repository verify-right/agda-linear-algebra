{-# OPTIONS --safe --without-K #-}
-- Shifted degree and pivot of a row of polynomials over a discrete field.
--
-- Fix a weight W = suc w and column shifts s. The monomial x^e in column j
-- has shifted degree W·e + s j. Monomials are ordered by shifted degree and
-- then by column: `key j e = j + n·(W·e + s j)`, which is injective. The
-- leading monomial of a nonzero row is its monomial of largest key
-- (`Lead v j e`); j is the pivot column and W·e + s j the shifted degree of
-- the row. With W = 1 this is the s-pivot of a row, ties going to the
-- rightmost column.
--
-- Reference: T. Mulders and A. Storjohann, On lattice reduction for
--   polynomial matrices, J. Symbolic Comput. 35 (2003) 377–401,
--   doi:10.1016/S0747-7171(02)00139-6, §2 (pivot index, weak Popov form).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.WeakPopov.Lead {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  {n : ℕ} (w : ℕ) (s : Fin n → ℕ)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_)
open import Algebra.Polynomial.Degree isField _≟_
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Ring using (+-identityˡ)
import LinearAlgebra.FieldIntegral
open Domain (LinearAlgebra.FieldIntegral.integral isField inverse) using (degree-*)
open import Data.Nat.Base using (zero; suc; _+_; _*_; _≤_; _<_; _%_; NonZero)
import Data.Nat.Properties as ℕP
open import Data.Nat.DivMod using ([m+kn]%n≡m%n; m<n⇒m%n≡m)
open import Data.Nat.Solver using (module +-*-Solver)
open import Data.Fin.Base using (toℕ; zero; suc)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Function.Base using (id)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂; subst; subst₂)

Row : Set
Row = Fin n → Poly

-- Equality of rows.
infix 4 _≈ʳ_
_≈ʳ_ : Row → Row → Set
u ≈ʳ v = ∀ j → u j ≈ₚ v j

ZeroRow : Row → Set
ZeroRow v = ∀ j → Zero (v j)

------------------------------------------------------------------------
-- The monomial order.

W : ℕ
W = suc w

sdeg : Fin n → ℕ → ℕ
sdeg j e = W * e + s j

key : Fin n → ℕ → ℕ
key j e = toℕ j + sdeg j e * n

private
  instance
    nonZero : ∀ {j : Fin n} → NonZero n
    nonZero {j} = FinP.nonZeroIndex j

  residue : ∀ (j : Fin n) d → _%_ (toℕ j + d * n) n ⦃ nonZero {j} ⦄ ≡ toℕ j
  residue j d = trans ([m+kn]%n≡m%n (toℕ j) d n ⦃ nonZero {j} ⦄) (m<n⇒m%n≡m ⦃ nonZero {j} ⦄ (FinP.toℕ<n j))

key-column : ∀ {j j′ e e′} → key j e ≡ key j′ e′ → j ≡ j′
key-column {j} {j′} {e} {e′} eq = FinP.toℕ-injective
  (trans (sym (residue j (sdeg j e)))
    (trans (cong (λ k → _%_ k n ⦃ nonZero {j} ⦄) eq) (residue j′ (sdeg j′ e′))))

key-mono : ∀ j {d e} → d ≤ e → key j d ≤ key j e
key-mono j le = ℕP.+-monoʳ-≤ (toℕ j) (ℕP.*-monoˡ-≤ n (ℕP.+-monoˡ-≤ (s j) (ℕP.*-monoʳ-≤ W le)))

key-cancel : ∀ j {d e} → key j d ≤ key j e → d ≤ e
key-cancel j {d} {e} le = ℕP.≮⇒≥ λ e<d → ℕP.<⇒≱ (strict e<d) le
  where
  strict : e < d → key j e < key j d
  strict lt = ℕP.+-monoʳ-< (toℕ j) (ℕP.*-monoˡ-< n ⦃ nonZero {j} ⦄
    (ℕP.+-monoˡ-< (s j) (ℕP.*-monoʳ-< W lt)))

key-exponent : ∀ {j e e′} → key j e ≡ key j e′ → e ≡ e′
key-exponent {j} eq = ℕP.≤-antisym (key-cancel j (ℕP.≤-reflexive eq)) (key-cancel j (ℕP.≤-reflexive (sym eq)))

-- Multiplying by x^a raises every key by the same amount.
key-shift : ∀ j a e → key j (a + e) ≡ key j e + W * a * n
key-shift j a e = solve 6 (λ t W a e s n → t :+ (W :* (a :+ e) :+ s) :* n := t :+ (W :* e :+ s) :* n :+ W :* a :* n)
  refl (toℕ j) W a e (s j) n
  where open +-*-Solver

-- The order refines the shifted degree.
key-sdeg : ∀ {j j′ e e′} → key j e ≤ key j′ e′ → sdeg j e ≤ sdeg j′ e′
key-sdeg {j} {j′} {e} {e′} le = ℕP.≮⇒≥ λ lt → ℕP.<⇒≱ (small lt) le
  where
  small : sdeg j′ e′ < sdeg j e → key j′ e′ < key j e
  small lt = ℕP.<-≤-trans (ℕP.+-monoˡ-< (sdeg j′ e′ * n) (FinP.toℕ<n j′))
    (ℕP.≤-trans (ℕP.*-monoˡ-≤ n lt) (ℕP.m≤n+m _ (toℕ j)))

------------------------------------------------------------------------
-- Leading monomials.

degree-≥ : ∀ {p d e} → Degree p d → coeff p e ≢ 0# → e ≤ d
degree-≥ D nz = ℕP.≮⇒≥ λ lt → nz (above D _ lt)

record Lead (v : Row) (j : Fin n) (e : ℕ) : Set where
  constructor lead-at
  field
    pivot : Degree (v j) e
    largest : ∀ j′ e′ → coeff (v j′) e′ ≢ 0# → key j′ e′ ≤ key j e
open Lead public

lead-cong : ∀ {u v j e} → u ≈ʳ v → Lead u j e → Lead v j e
lead-cong eq L = lead-at (degree-cong (eq _) (pivot L))
  λ j′ e′ nz → largest L j′ e′ λ z → nz (trans (sym (at (eq j′) e′)) z)

lead-nonzero : ∀ {v j e} → Lead v j e → ZeroRow v → ∀ {X : Set} → X
lead-nonzero L z = ⊥-elim (degree-nonzero (pivot L) (z _))

lead-unique : ∀ {v j e j′ e′} → Lead v j e → Lead v j′ e′ → j ≡ j′ × e ≡ e′
lead-unique {v} {j} {e} {j′} {e′} L M = column , key-exponent (trans eq (cong (λ c → key c e′) (sym column)))
  where
  eq : key j e ≡ key j′ e′
  eq = ℕP.≤-antisym (largest M j e (leading (pivot L))) (largest L j′ e′ (leading (pivot M)))
  column : j ≡ j′
  column = key-column {e = e} {e′ = e′} eq

data RowView (v : Row) : Set where
  zero-row : ZeroRow v → RowView v
  lead : ∀ j e → Lead v j e → RowView v

private
  Best : ∀ {m} → Row → (Fin m → Fin n) → Set
  Best {m} v f = (∀ i → Zero (v (f i))) ⊎ (Σ (Fin m) λ i → Σ ℕ λ e → Degree (v (f i)) e ×
    (∀ i′ e′ → coeff (v (f i′)) e′ ≢ 0# → key (f i′) e′ ≤ key (f i) e))

  zero-coeff : ∀ {p e} → Zero p → coeff p e ≢ 0# → ∀ {X : Set} → X
  zero-coeff z nz = ⊥-elim (nz (at z _))

  best : ∀ m v (f : Fin m → Fin n) → Best v f
  best zero v f = inj₁ λ ()
  best (suc m) v f = combine (view (v (f zero))) (best m v (λ i → f (suc i)))
    where
    combine : View (v (f zero)) → Best v (λ i → f (suc i)) → Best v f
    combine (zero-poly z) (inj₁ zs) = inj₁ λ { zero → z ; (suc i) → zs i }
    combine (zero-poly z) (inj₂ (i , e , D , top)) = inj₂ (suc i , e , D ,
      λ { zero e′ nz → zero-coeff z nz ; (suc i′) e′ nz → top i′ e′ nz })
    combine (degree d D _) (inj₁ zs) = inj₂ (zero , d , D ,
      λ { zero e′ nz → key-mono (f zero) (degree-≥ D nz) ; (suc i′) e′ nz → zero-coeff (zs i′) nz })
    combine (degree d D _) (inj₂ (i , e , E , top)) with key (f zero) d ℕP.≤? key (f (suc i)) e
    ... | yes le = inj₂ (suc i , e , E ,
          λ { zero e′ nz → ℕP.≤-trans (key-mono (f zero) (degree-≥ D nz)) le ; (suc i′) e′ nz → top i′ e′ nz })
    ... | no gt = inj₂ (zero , d , D ,
          λ { zero e′ nz → key-mono (f zero) (degree-≥ D nz)
            ; (suc i′) e′ nz → ℕP.≤-trans (top i′ e′ nz) (ℕP.<⇒≤ (ℕP.≰⇒> gt)) })

row-view : ∀ v → RowView v
row-view v with best n v id
... | inj₁ z = zero-row z
... | inj₂ (j , e , D , top) = lead j e (lead-at D top)

------------------------------------------------------------------------
-- Shifted degree at most t.

Bounded : ℕ → Row → Set
Bounded t v = ∀ j e → coeff (v j) e ≢ 0# → sdeg j e ≤ t

bounded-lead : ∀ {t v j e} → Lead v j e → sdeg j e ≤ t → Bounded t v
bounded-lead L le j′ e′ nz = ℕP.≤-trans (key-sdeg (largest L j′ e′ nz)) le

lead-bounded : ∀ {t v j e} → Lead v j e → Bounded t v → sdeg j e ≤ t
lead-bounded L b = b _ _ (leading (pivot L))

------------------------------------------------------------------------
-- Multiples and sums.

lead-* : ∀ {a α v j e} → Degree a α → Lead v j e → Lead (λ k → a *ₚ v k) j (α + e)
lead-* {a} {α} {v} {j} {e} D L = lead-at (degree-* D (pivot L)) top
  where
  top : ∀ j′ e′ → coeff (a *ₚ v j′) e′ ≢ 0# → key j′ e′ ≤ key j (α + e)
  top j′ e′ nz with view (v j′)
  ... | zero-poly z = zero-coeff (≈-trans (*-comm a (v j′)) (zero-* a z)) nz
  ... | degree d E _ = ℕP.≤-trans (key-mono j′ (degree-≥ (degree-* D E) nz))
    (subst₂ _≤_ (sym (key-shift j′ α d)) (sym (key-shift j α e))
      (ℕP.+-monoˡ-≤ (W * α * n) (largest L j′ d (leading E))))

private
  coeff-sum : ∀ p q k → coeff p k ≡ 0# → coeff (p +ₚ q) k ≡ coeff q k
  coeff-sum p q k z = trans (coeff-+ p q k) (trans (cong (λ c → CommutativeRing._+_ Ring c (coeff q k)) z) (+-identityˡ _))

-- Adding a row with a different pivot and a smaller key keeps the lead.
lead-+ : ∀ {u v j e j′ e′} → Lead u j e → Lead v j′ e′ → j ≢ j′ → key j′ e′ ≤ key j e →
  Lead (λ k → u k +ₚ v k) j e
lead-+ {u} {v} {j} {e} {j′} {e′} L M j≢ le = lead-at (degree-at nonzero high) top
  where
  -- The other row has nothing in column j from degree e on.
  vanishes : ∀ k → e ≤ k → coeff (v j) k ≡ 0#
  vanishes k e≤k with coeff (v j) k ≟ 0#
  ... | yes z = z
  ... | no nz = ⊥-elim (j≢ (sym (key-column {e = e′} {e′ = e} (ℕP.≤-antisym le (ℕP.≤-trans (key-mono j e≤k) (largest M j k nz))))))
  plus : ∀ k → coeff (v j) k ≡ 0# → coeff (u j +ₚ v j) k ≡ coeff (u j) k
  plus k z = trans (at (+-comm (u j) (v j)) k) (coeff-sum (v j) (u j) k z)
  nonzero : coeff (u j +ₚ v j) e ≢ 0#
  nonzero z = leading (pivot L) (trans (sym (plus e (vanishes e ℕP.≤-refl))) z)
  high : ∀ k → e < k → coeff (u j +ₚ v j) k ≡ 0#
  high k lt = trans (plus k (vanishes k (ℕP.<⇒≤ lt))) (above (pivot L) k lt)
  top : ∀ i k → coeff (u i +ₚ v i) k ≢ 0# → key i k ≤ key j e
  top i k nz with coeff (u i) k ≟ 0#
  ... | no nzu = largest L i k nzu
  ... | yes z = ℕP.≤-trans (largest M i k λ zv → nz (trans (coeff-sum (u i) (v i) k z) zv)) le
