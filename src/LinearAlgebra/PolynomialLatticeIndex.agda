{-# OPTIONS --safe --without-K #-}
-- The index of a full-rank polynomial lattice is the degree of its determinant.
--
-- Let K be a field and M an n × n matrix over K[X] with det M ≠ 0. The columns of M span a lattice L = M·K[X]^n.
-- `lattice-index` is a K-linear isomorphism K[X]^n / L ≅ K^e with e = deg det M (a `Sys` of
-- `Algebra.CoordinateSystem`); by `dimension-unique` the length e is the only one possible, so
--   dim_K K[X]^n / M·K[X]^n = deg det M.
-- Proof: the Smith form U·M·V = diag(d₀, …, d_{n−1}) gives K[X]^n / L ≅ ⊕ K[X]/(dᵢ) through v ↦ U·v
-- (`Matrix.QuotientRelation.cong-equivalent`); K[X]/(dᵢ) ≅ K^{deg dᵢ} (`Algebra.Polynomial.QuotientCoordinates`);
-- and det M is an associate of d₀⋯d_{n−1} (`Algebra.SmithDeterminantValuation.det-associate`), so
-- deg det M = Σ deg dᵢ.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §7 and Ch. XIII §4;
--   F. Hess, Computing Riemann–Roch spaces in algebraic function fields and related topics, J. Symbolic Comput. 33
--   (2002) 425–445, §4 (determinant degree as lattice discriminant), https://doi.org/10.1006/jsco.2001.0513.
--
-- Relative index (`relative-index`): for L = M′·T·K[X]^n ⊆ L′ = M′·K[X]^n with det M′, det T ≠ 0, writing elements
-- of L′ in the basis M′ gives L′/L ≅ K[X]^n / T·K[X]^n ≅ K^(deg det T). The basis M′ is injective because
-- coadj M′ · M′ = det M′ · I (`Matrix.CoAdjugate`) and K[X] is a domain. `index-additive`:
-- deg det (M′·T) = deg det M′ + deg det T.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.PolynomialLatticeIndex {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Relation.Nullary using (¬_; yes; no; does)
open import Relation.Nullary.Decidable using (dec-false)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; _·_; ·-cong)
open import Algebra.Polynomial.Degree isField _≟_
open import Algebra.Polynomial.Euclid isField _≟_ inverse using (module Normal; monic-top; monic-above)
open import Algebra.PolynomialEuclidean isField _≟_ inverse 1≢0 using (euclidean; measure; smith; Result)
open import Polynomial.MixedRadixBasis Ring using (Monic)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix; _≋_; _·_; I; ·-cong; ·-assoc; ·-identityˡ; sum-cong-≋; *-distribˡ-sum; delta-left)
open import Matrix.Equivalence polyRing using (Equivalent; left-factor; left-invertible; right) renaming (inverse to minv)
open import Matrix.Determinant polyRing using (det; det-mul)
open import Matrix.CoAdjugate polyRing using (coadj; left-coadjugate)
open import Matrix.QuotientRelation polyRing using (Col; Cong; _⊞_; ·-distribˡ; cong-resp; cong-left; cong-equivalent; cong-equivalent⁻)
open import Matrix.QuotientDiagonal polyRing using (diag; cong-diag; diag-cong)
open import Matrix.QuotientAlgebra polyRing using (_◇_; mul-◇)
open import Algebra.SmithDivisors polyRing using (factor; product)
open import Algebra.SmithEntries polyRing using (δ; smith-entry)
open import Algebra.SmithDeterminantValuation polyRing euclidean measure using (det-associate; zero-pivot)

private
  K = Ring
  module PR = CommutativeRing polyRing
  zero? : ∀ a → Relation.Nullary.Dec (a ≡ 0#)
  zero? a = a ≟ 0#

open import Algebra.Polynomial.QuotientCoordinates K zero? inverse 1≢0 using (Mod; Sys; monic-quotient; associate-quotient)
open import Algebra.Polynomial.DiagonalQuotientCoordinates K zero? inverse 1≢0 using (SysC; Diag; total; columns; _⋆_; relabelC; pullbackC)

------------------------------------------------------------------------
-- One nonzero polynomial: K[X]/(b) ≅ K^(deg b).

nonzero-quotient : ∀ {b e} → Degree b e → Sys (Mod b) e
nonzero-quotient {b} {e} D = associate-quotient b≈′ m≈′ (monic-quotient m monic-m)
  where
  open Normal D using (c; ci; m; b≈; m≈)
  b≈′ : b ≈ₚ m *ₚ const c
  b≈′ = ≈-trans b≈ (≈-sym (*-const m c))
  m≈′ : m ≈ₚ b *ₚ const ci
  m≈′ = ≈-trans m≈ (≈-sym (*-const b ci))
  monic-m : Monic e m
  monic-m = record { below = λ i lt → monic-above e _ i lt ; top = monic-top e _ }

------------------------------------------------------------------------
-- Degrees.

private
  integral : ∀ {a b} → a ≢ 0# → b ≢ 0# → a ⊗ b ≢ 0#
  integral {a} {b} a≢0 b≢0 ab≡0 = b≢0 (begin
    b              ≡⟨ P.sym (K.*-identityˡ b) ⟩
    𝟙 ⊗ b          ≡⟨ P.cong (_⊗ b) (P.sym (P.trans (K.*-comm a⁻¹ a) (proj₂ (inverse a a≢0)))) ⟩
    (a⁻¹ ⊗ a) ⊗ b  ≡⟨ K.*-assoc a⁻¹ a b ⟩
    a⁻¹ ⊗ (a ⊗ b)  ≡⟨ P.cong (a⁻¹ ⊗_) ab≡0 ⟩
    a⁻¹ ⊗ 𝟘        ≡⟨ K.zeroʳ a⁻¹ ⟩
    𝟘              ∎)
    where
    open P.≡-Reasoning
    module K = CommutativeRing Ring
    a⁻¹ = proj₁ (inverse a a≢0)

  open Domain integral using (degree-*; cancel)

  -- A nonzero polynomial has a degree.
  degree-of : ∀ q → ¬ Zero q → Σ ℕ (Degree q)
  degree-of q nz with view q
  ... | zero-poly z = ⊥-elim (nz z)
  ... | degree d D _ = d , D

  product-degree : ∀ k (g : ℕ → Poly) (e : Fin k → ℕ) → (∀ i → Degree (g (toℕ i)) (e i)) → Degree (product g k) (total e)
  product-degree zero g e h = degree-at 1≢0 λ { (suc i) _ → P.refl }
  product-degree (suc k) g e h = degree-* (h Fin.zero) (product-degree k (λ i → g (suc i)) (λ i → e (Fin.suc i)) (λ i → h (Fin.suc i)))

  -- Associates have the same degree.
  associate-degree : ∀ {a b x y d e} → a ≈ₚ b *ₚ x → b ≈ₚ a *ₚ y → Degree a d → Degree b e → d ≡ e
  associate-degree {a} {b} {x} {y} {d} {e} a≈ b≈ Da Db = NP.≤-antisym (le b≈ Da Db) (le a≈ Db Da)
    where
    le : ∀ {p q z dp dq} → p ≈ₚ q *ₚ z → Degree q dq → Degree p dp → dq ℕ.≤ dp
    le {p} {q} {z} {dp} {dq} p≈ Dq Dp with view z
    ... | zero-poly z0 = ⊥-elim (degree-nonzero Dp (≈-trans p≈ (≈-trans (PR.*-congˡ {q} z0) (PR.zeroʳ q))))
    ... | degree dz Dz _ = P.subst (dq ℕ.≤_) (degree-unique (degree-cong (≈-sym p≈) (degree-* Dq Dz)) Dp) (NP.m≤m+n dq dz)

  δ≈I : ∀ {n} (i j : Fin n) → δ i j ≈ₚ I i j
  δ≈I Fin.zero Fin.zero = ≈-refl
  δ≈I Fin.zero (Fin.suc j) = ≈-refl
  δ≈I (Fin.suc i) Fin.zero = ≈-refl
  δ≈I (Fin.suc i) (Fin.suc j) = δ≈I i j

------------------------------------------------------------------------
-- The lattice index.

module _ {n : ℕ} (M : Matrix n n) (nz : ¬ Zero (det M)) where
  private
    r = smith M
    s = Result.normal r
    E = Result.equivalent r
    Dm = Result.D r
    U = left-factor E
    U⁻¹ = minv (left-invertible E)

    p : Fin n → Poly
    p i = factor s (toℕ i)

    D≋ : Dm ≋ diag p
    D≋ i j = ≈-trans (smith-entry s i j) (≈-trans (PR.*-congˡ {factor s (toℕ i)} (δ≈I i j)) (PR.*-comm (p i) (I i j)))

    assoc = det-associate r
    P∏ = product (factor s) n

    p-nz : ∀ i → ¬ Zero (p i)
    p-nz i z = nz (≈-trans (proj₂ (proj₂ assoc)) (≈-trans (PR.*-congʳ {proj₁ (proj₂ assoc)} (zero-pivot n (factor s) (toℕ i) (FinP.toℕ<n i) z)) (PR.zeroˡ (proj₁ (proj₂ assoc)))))

    e : Fin n → ℕ
    e i = proj₁ (degree-of (p i) (p-nz i))

    De : ∀ i → Degree (p i) (e i)
    De i = proj₂ (degree-of (p i) (p-nz i))

    -- Σ deg dᵢ = deg det M.
    degree-sum : ∀ {d} → Degree (det M) d → total e ≡ d
    degree-sum Ddet = associate-degree (proj₂ (proj₁ assoc)) (proj₂ (proj₂ assoc)) (product-degree n (factor s) e De) Ddet

    S-diag : SysC n (Cong Dm) (total e)
    S-diag = relabelC (λ c → cong-resp (λ i j → ≈-sym (D≋ i j)) (λ _ _ → ≈-refl) (λ _ _ → ≈-refl) (diag-cong p c))
      (λ c → cong-diag p (cong-resp D≋ (λ _ _ → ≈-refl) (λ _ _ → ≈-refl) c))
      (columns p e (λ i → nonzero-quotient (De i)))

    ⋆≋◇ : ∀ {m} a (v : Col m) → (a ⋆ v) ≋ (const a ◇ v)
    ⋆≋◇ a v i j = ≈-sym (≈-trans (PR.*-comm (const a) (v i j)) (*-const (v i j) a))

    S-U : SysC n (λ v w → Cong Dm (U · v) (U · w)) (total e)
    S-U = pullbackC (U ·_) (U⁻¹ ·_) (λ f → ·-cong {A = U} {A′ = U} (λ _ _ → ≈-refl) f) (λ v w → ·-distribˡ U v w)
      (λ a v → λ i j → ≈-trans (·-cong {A = U} {A′ = U} (λ _ _ → ≈-refl) (⋆≋◇ a v) i j) (≈-trans (mul-◇ U (const a) v i j) (≈-sym (⋆≋◇ a (U · v) i j))))
      (λ v i j → ≈-trans (≈-sym (·-assoc U U⁻¹ v i j)) (≈-trans (·-cong {B = v} {B′ = v} (right (left-invertible E)) (λ _ _ → ≈-refl) i j) (·-identityˡ v i j)))
      S-diag

  -- K[X]^n / M·K[X]^n ≅ K^(deg det M).
  lattice-index : ∀ {d} → Degree (det M) d → SysC n (Cong M) d
  lattice-index Ddet = P.subst (SysC n (Cong M)) (degree-sum Ddet)
    (relabelC (cong-equivalent⁻ E) (cong-equivalent E) S-U)

------------------------------------------------------------------------
-- The relative index of L = M′·T·K[X]^n in L′ = M′·K[X]^n.

module _ {n : ℕ} (M′ T : Matrix n n) (nz′ : ¬ Zero (det M′)) where
  private
    C = coadj M′
    δ′ = det M′

    -- coadj M′ · (M′ · v) = det M′ · v.
    scale : ∀ (v : Col n) i j → (C · (M′ · v)) i j ≈ₚ δ′ *ₚ v i j
    scale v i j = ≈-trans (≈-sym (·-assoc C M′ v i j)) (≈-trans (·-cong {B = v} {B′ = v} (left-coadjugate M′) (λ _ _ → ≈-refl) i j)
      (≈-trans (sum-cong-≋ {n} (λ l → PR.*-assoc δ′ (I i l) (v l j))) (≈-trans (≈-sym (*-distribˡ-sum δ′ (λ l → I i l *ₚ v l j)))
        (PR.*-congˡ {δ′} (delta-left i (λ l → v l j))))))

    -- Cancelling the injective basis M′.
    unbase : ∀ {c c′ : Col n} → Cong (M′ · T) (M′ · c) (M′ · c′) → Cong T c c′
    unbase {c} {c′} k@(z , _) = z , λ i j → cancel δ′ nz′ (begin
      δ′ *ₚ c i j                                 ≈⟨ ≈-sym (scale c i j) ⟩
      (C · (M′ · c)) i j                          ≈⟨ q i j ⟩
      (C · (M′ · c′)) i j +ₚ ((C · (M′ · T)) · z) i j  ≈⟨ +-cong (scale c′ i j) (≈-trans (·-assoc C (M′ · T) z i j)
                                                         (·-cong {A = C} {A′ = C} (λ _ _ → ≈-refl) (·-assoc M′ T z) i j)) ⟩
      δ′ *ₚ c′ i j +ₚ (C · (M′ · (T · z))) i j      ≈⟨ +-cong ≈-refl (scale (T · z) i j) ⟩
      δ′ *ₚ c′ i j +ₚ δ′ *ₚ (T · z) i j             ≈⟨ ≈-sym (PR.distribˡ δ′ (c′ i j) ((T · z) i j)) ⟩
      δ′ *ₚ (c′ i j +ₚ (T · z) i j)                 ∎)
      where
      open import Relation.Binary.Reasoning.Setoid PR.setoid
      q = proj₂ (cong-left C {M′ · T} {M′ · c} {M′ · c′} k)

  -- L′/L ≅ K^(deg det T), in the coordinates of the basis M′ of L′.
  relative-index : (nzT : ¬ Zero (det T)) → ∀ {d} → Degree (det T) d → SysC n (λ c c′ → Cong (M′ · T) (M′ · c) (M′ · c′)) d
  relative-index nzT D = relabelC (λ {c} {c′} → cong-left M′ {T} {c} {c′}) unbase (lattice-index T nzT D)

-- deg det (M′·T) = deg det M′ + deg det T.
index-additive : ∀ {n} (M′ T : Matrix n n) {a b} → Degree (det M′) a → Degree (det T) b → Degree (det (M′ · T)) (a ℕ.+ b)
index-additive M′ T Da Db = degree-cong (≈-sym (det-mul M′ T)) (degree-* Da Db)
