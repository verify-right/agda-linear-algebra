{-# OPTIONS --safe --without-K #-}
-- The weak Popov form of a nonsingular square polynomial matrix.
--
-- Let B be an n×n matrix over K[x] (K a field) with det B ≠ 0, and B′ = U·B its weak Popov form
-- (`LinearAlgebra.WeakPopov.weak-popov`, shift 0). Then every row of B′ is nonzero, so it has a
-- leading position (π i, ρᵢ); the pivots π are distinct; and deg det B = Σᵢ ρᵢ (`square-reduced`).
-- Proof: det B = det U⁻¹ · det B′ and det B′ = det U · det B (`det-mul`), so det B′ ≠ 0, and a zero row
-- would give det B′ = 0 (`det-row-scale` with the factor 0 on that row). Hence
-- `LinearAlgebra.WeakPopov.Determinant.det-degree` applies to B′; since det U · det U⁻¹ = 1 the
-- unit det U⁻¹ has degree 0, and deg det B = deg det B′.
--
-- Reference: F. Hess, Computing Riemann–Roch spaces in algebraic function fields and related
--   topics, J. Symbolic Comput. 33 (2002) 425–445, doi:10.1006/jsco.2001.0513, Lemma 4.1 (iv);
--   T. Mulders and A. Storjohann, J. Symbolic Comput. 35 (2003) 377–401, §2.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module LinearAlgebra.WeakPopov.Square {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  {n : ℕ}
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_; _·_; ·-cong)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Degree isField _≟_ using (Degree; Zero; degree-cong; degree-unique; view; zero-poly; degree; module Domain)
open import LinearAlgebra.WeakPopov isField _≟_ inverse {n} 0 (λ _ → 0) using (Reduced; weak-popov; Lead; ZeroRow; RowView; zero-row; lead; row-view)
open import LinearAlgebra.WeakPopov.Determinant isField _≟_ inverse 1≢0 {n} using (det-degree)
open import Matrix.DeterminantTopCoefficient isField using (total)
open import Matrix.Base (CommutativeRing.semiring polyRing) using (Matrix; _≋_; _·_; ·-assoc; ·-cong; ·-identityˡ)
open import Matrix.Equivalence polyRing using (RowEquivalent; U; U-invertible; row-certificate) renaming (inverse to minv; left to mleft; right to mright)
open import Matrix.Determinant polyRing using (det; det-mul; det-cong; det-row-scale; ∏)
import LinearAlgebra.FieldIntegral
open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Nat.Properties as ℕP
open import Data.Fin.Base as Fin using (Fin)
open import Data.List.Base using ([])
import Data.Fin.Properties as FinP
open import Data.Vec.Base using (tabulate)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
import Relation.Nullary
import Relation.Binary.PropositionalEquality as P

private
  module PR = CommutativeRing polyRing
  open Domain (LinearAlgebra.FieldIntegral.integral isField inverse) using (degree-*)

  degree-of : ∀ q → ¬ Zero q → Σ ℕ (Degree q)
  degree-of q nz with view q
  ... | zero-poly z = ⊥-elim (nz z)
  ... | degree d D _ = d , D

  ∏-zero : ∀ {m} (x : Fin m → Poly) k → x k ≈ₚ [] → ∏ x ≈ₚ []
  ∏-zero x Fin.zero z = zero-* (∏ (λ i → x (Fin.suc i))) z
  ∏-zero x (Fin.suc k) z = ≈-trans (*-congʳ (x Fin.zero) (∏-zero (λ i → x (Fin.suc i)) k z)) (*-zeroʳ (x Fin.zero))

  -- A matrix with a zero row has determinant 0.
  det-zero-row : (N : Matrix n n) (k : Fin n) → ZeroRow (N k) → Zero (det N)
  det-zero-row N k z = ≈-trans (≈-sym (det-cong scaled)) (≈-trans (det-row-scale x N) (zero-* (det N) (∏-zero x k x-k)))
    where
    pick : ∀ {i} → Relation.Nullary.Dec (i ≡ k) → Poly
    pick (yes _) = []
    pick (no _) = const 1#
    x : Fin n → Poly
    x i = pick (i FinP.≟ k)
    x-k : x k ≈ₚ []
    x-k = go (k FinP.≟ k)
      where
      go : (d : Relation.Nullary.Dec (k ≡ k)) → pick d ≈ₚ []
      go (yes _) = ≈-refl
      go (no ne) = ⊥-elim (ne P.refl)
    scaled : (λ i j → x i *ₚ N i j) ≋ N
    scaled i j = go (i FinP.≟ k)
      where
      go : (d : Relation.Nullary.Dec (i ≡ k)) → pick d *ₚ N i j ≈ₚ N i j
      go (yes P.refl) = ≈-sym (z j)
      go (no _) = *-identityˡ (N i j)

module _ (B : Matrix n n) (nz : ¬ Zero (det B)) where
  private
    R = weak-popov B
    B′ = Reduced.form R
    E = Reduced.equivalent R
    V = U E
    V⁻¹ = minv (U-invertible E)

    det-B′ : det B′ ≈ₚ det V *ₚ det B
    det-B′ = ≈-trans (≈-sym (det-cong (row-certificate E))) (det-mul V B)

    det-B : det B ≈ₚ det V⁻¹ *ₚ det B′
    det-B = ≈-trans (det-cong back) (≈-trans (det-cong (·-cong {A = V⁻¹} {A′ = V⁻¹} (λ _ _ → ≈-refl) (row-certificate E))) (det-mul V⁻¹ B′))
      where
      back : B ≋ V⁻¹ · (V · B)
      back i j = ≈-sym (≈-trans (≈-sym (·-assoc V⁻¹ V B i j)) (≈-trans (·-cong {B = B} {B′ = B} (mleft (U-invertible E)) (λ _ _ → ≈-refl) i j) (·-identityˡ B i j)))

    nz′ : ¬ Zero (det B′)
    nz′ z = nz (≈-trans det-B (≈-trans (*-congʳ (det V⁻¹) z) (*-zeroʳ (det V⁻¹))))

    nz⁻¹ : ¬ Zero (det V⁻¹)
    nz⁻¹ z = nz (≈-trans det-B (zero-* (det B′) z))

    nzV : ¬ Zero (det V)
    nzV z = nz′ (≈-trans det-B′ (zero-* (det B) z))

    leading-of : ∀ i → (r : RowView (B′ i)) → Σ (Fin n) λ j → Σ ℕ λ e → Lead (B′ i) j e
    leading-of i (zero-row z) = ⊥-elim (nz′ (det-zero-row B′ i z))
    leading-of i (lead j e L) = j , e , L

  pivot : Fin n → Fin n
  pivot i = proj₁ (leading-of i (row-view (B′ i)))

  degrees : Fin n → ℕ
  degrees i = proj₁ (proj₂ (leading-of i (row-view (B′ i))))

  leads : ∀ i → Lead (B′ i) (pivot i) (degrees i)
  leads i = proj₂ (proj₂ (leading-of i (row-view (B′ i))))

  distinct : ∀ {i j} → pivot i ≡ pivot j → i ≡ j
  distinct {i} {j} eq = Reduced.popov R i j (pivot j) (degrees i) (degrees j) (P.subst (λ c → Lead (B′ i) c (degrees i)) eq (leads i)) (leads j)

  -- deg det B′ = Σ ρᵢ (Hess, Lemma 4.1 (iv)).
  form-degree : Degree (det B′) (total (tabulate degrees))
  form-degree = det-degree B′ pivot degrees leads distinct

  -- deg det B = Σ ρᵢ.
  square-reduced : Degree (det B) (total (tabulate degrees))
  square-reduced = P.subst (Degree (det B)) zero-a (degree-cong (≈-sym det-B) (degree-* Da form-degree))
    where
    a = proj₁ (degree-of _ nz⁻¹)
    Da = proj₂ (degree-of _ nz⁻¹)
    b = proj₁ (degree-of _ nzV)
    Db = proj₂ (degree-of _ nzV)
    σ = total (tabulate degrees)
    -- det B′ = det V · det V⁻¹ · det B′, so σ = b + (a + σ).
    loop : σ ≡ b ℕ.+ (a ℕ.+ σ)
    loop = degree-unique form-degree (degree-cong (≈-sym (≈-trans det-B′ (*-congʳ (det V) det-B))) (degree-* Db (degree-* Da form-degree)))
    zero-a : a ℕ.+ σ ≡ σ
    zero-a = ℕP.≤-antisym (ℕP.≤-trans (ℕP.m≤n+m (a ℕ.+ σ) b) (ℕP.≤-reflexive (P.sym loop))) (ℕP.m≤n+m σ a)
