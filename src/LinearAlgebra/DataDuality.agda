{-# OPTIONS --safe --without-K #-}
-- Equality half of the multiplicity-code duality for arbitrary `PairingData.Data` (a product of heterogeneous variables).
-- Same argument as `TensorDuality.power-dual`, with all Kronecker bookkeeping already inside `_⊗D_`:
-- `data-dual`: if the functional c on jets (index Fin q) vanishes on all jets of level < k, then c = M·J·u with u supported on level ≤ T − k.
-- `data-dual⁻¹`: conversely every such M·J·u annihilates the jets of level < k (uses `Hvan`: H vanishes below total level T).
open import Algebra.Bundles using (CommutativeRing)
module LinearAlgebra.DataDuality {c ℓr} (R : CommutativeRing c ℓr) where

open CommutativeRing R using (Carrier; _≈_; _*_; 0#; refl; sym; trans; semiring; zeroʳ; zeroˡ; *-comm; *-assoc)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _·_; _≋_; I; _ᵀ; ∑-comm; delta-left; delta-right; ·-assoc; *-distribˡ-sum; *-distribʳ-sum; ≋-sym; ≋-trans)
open import LinearAlgebra.LevelTriangular R using (level-injective-below)
open import LinearAlgebra.PowerFootprint R using (mulVec; assoc-vec; sum-zeros)
open import LinearAlgebra.TensorPairing R using (form; form-factor; form-vanishing)
open import LinearAlgebra.PairingData R
open import Data.Nat.Base as ℕ using (ℕ; _<_; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin)
import Data.Fin.Properties as FP
open import Data.Empty using (⊥-elim)
open import Matrix.CauchyBinet R using (I-off)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as ≡

module _ {q : ℕ} (D : Data q) where
  coeffs : (Fin q → Carrier) → Fin q → Carrier
  coeffs c e = sum {q} (λ ρ → c ρ * J D ρ e)

  data-dual : ∀ k → k ≤ T D → ∀ (c : Fin q → Carrier) → (∀ e → δ D e < k → coeffs c e ≈ 0#) →
    Σ (Fin q → Carrier) λ u → (∀ e → T D ∸ k < δ D e → u e ≈ 0#) × ∀ ρ → c ρ ≈ mulVec (M D) (mulVec (J D) u) ρ
  data-dual k k≤ c ann = u , u-supp , rep
    where
    y = coeffs c
    w = mulVec (G D) y
    Kw : ∀ e → sum {q} (λ κ → K D e κ * w κ) ≈ y e
    Kw e = trans (assoc-vec (K D) (G D) y e) (trans (sum-cong-≋ {q} (λ j → CommutativeRing.*-cong R (KG D e j) refl)) (delta-left e y))
    w-low : ∀ κ → δ D κ < k → w κ ≈ 0#
    w-low = level-injective-below (K D) (δ D) k (tK D) (λ L _ → dK D L) w (λ e lt → trans (Kw e) (ann e lt))
    u = mulVec (Rm D) w
    u-supp : ∀ e → T D ∸ k < δ D e → u e ≈ 0#
    u-supp e gt = sum-zeros _ (λ f → term f (δ D f NP.<? k))
      where
      term : ∀ f → Dec (δ D f < k) → Rm D e f * w f ≈ 0#
      term f (yes lt) = trans (CommutativeRing.*-cong R refl (w-low f lt)) (zeroʳ _)
      term f (no ¬lt) = trans (CommutativeRing.*-cong R (Rsp D e f neq) refl) (zeroˡ _)
        where
        strict : T D < δ D e ℕ.+ δ D f
        strict = NP.≤-<-trans (NP.≤-reflexive (≡.sym (NP.m∸n+n≡m k≤))) (NP.+-mono-<-≤ gt (NP.≮⇒≥ ¬lt))
        neq : δ D e ℕ.+ δ D f ≡.≢ T D
        neq eq = NP.<⇒≢ strict (≡.sym eq)

    recover : ∀ (v : Fin q → Carrier) σ → v σ ≈ sum {q} (λ e → coeffs v e * N D e σ)
    recover v σ = trans (sym (delta-right σ v))
      (trans (sum-cong-≋ {q} (λ ρ → CommutativeRing.*-cong R refl (sym (JN D ρ σ))))
        (trans (sum-cong-≋ {q} (λ ρ → *-distribˡ-sum {q} (v ρ) (λ e → J D ρ e * N D e σ)))
          (trans (∑-comm {q} {q} (λ ρ e → v ρ * (J D ρ e * N D e σ)))
            (sum-cong-≋ {q} (λ e → trans (sum-cong-≋ {q} (λ ρ → sym (*-assoc _ _ _)))
              (sym (*-distribʳ-sum {q} (N D e σ) (λ ρ → v ρ * J D ρ e))))))))

    t = mulVec (J D) u
    z = mulVec (M D) t
    Hu : ∀ e → mulVec (H D) u e ≈ y e
    Hu e = trans (assoc-vec (H D) (Rm D) w e) (trans (sum-cong-≋ {q} (λ j → CommutativeRing.*-cong R (≋-sym (KR D) e j) refl)) (Kw e))
    Jt = J D ᵀ
    cz : ∀ e → coeffs z e ≈ y e
    cz e = trans (sum-cong-≋ {q} (λ ρ → *-comm _ _))
      (trans (assoc-vec Jt (M D) t e)
        (trans (assoc-vec (Jt · M D) (J D) u e)
          (trans (sum-cong-≋ {q} (λ j → CommutativeRing.*-cong R (·-assoc Jt (M D) (J D) e j) refl))
            (trans (sum-cong-≋ {q} (λ j → CommutativeRing.*-cong R (≋-sym (fac D) e j) refl)) (Hu e)))))

    rep : ∀ ρ → c ρ ≈ mulVec (M D) (mulVec (J D) u) ρ
    rep ρ = trans (recover c ρ) (trans (sum-cong-≋ {q} (λ e → CommutativeRing.*-cong R (sym (cz e)) refl)) (sym (recover z ρ)))

  -- Converse: every M·J·u with u of level ≤ T − k annihilates the jets of level < k  (`Hvan` and the factorisation of H).
  data-dual⁻¹ : ∀ k → k ≤ T D → ∀ (u : Fin q → Carrier) → (∀ e → T D ∸ k < δ D e → u e ≈ 0#) →
    ∀ e → δ D e < k → coeffs (mulVec (M D) (mulVec (J D) u)) e ≈ 0#
  data-dual⁻¹ k k≤ u us e lt = trans (sym link) (trans (sym (form-factor (J D) (M D) (H D) (fac D) Vcol Ucol)) orth)
    where
    Vcol Ucol : Matrix q 1
    Vcol x _ = I x e
    Ucol x _ = u x
    Bv = mulVec (J D) u
    VA : Matrix q 1
    VA = J D · Vcol
    vanish : ∀ e′ → k ≤ δ D e′ → Vcol e′ Fin.zero ≈ 0#
    vanish e′ ke′ with e′ FP.≟ e
    ... | yes ≡.refl = ⊥-elim (NP.<⇒≱ lt ke′)
    ... | no ne = I-off ne
    orth : form (H D) Vcol Ucol ≈ 0#
    orth = form-vanishing (H D) (δ D) (T D) k k≤ (Hvan D) Vcol Ucol vanish us
    colA : ∀ i → VA i Fin.zero ≈ J D i e
    colA i = delta-right e (λ x → J D i x)
    inner : ∀ j → sum {q} (λ i → VA i Fin.zero * M D i j) * Bv j ≈ sum {q} (λ i → (VA i Fin.zero * M D i j) * Bv j)
    inner j = *-distribʳ-sum {q} (Bv j) (λ i → VA i Fin.zero * M D i j)
    row : ∀ i → sum {q} (λ j → (VA i Fin.zero * M D i j) * Bv j) ≈ mulVec (M D) Bv i * J D i e
    row i = trans (sum-cong-≋ {q} (λ j → *-assoc (VA i Fin.zero) (M D i j) (Bv j)))
      (trans (sym (*-distribˡ-sum {q} (VA i Fin.zero) (λ j → M D i j * Bv j)))
        (trans (CommutativeRing.*-cong R (colA i) refl) (*-comm (J D i e) (mulVec (M D) Bv i))))
    link : form (M D) VA (J D · Ucol) ≈ coeffs (mulVec (M D) Bv) e
    link = trans (sum-cong-≋ {q} inner) (trans (∑-comm {q} {q} (λ j i → (VA i Fin.zero * M D i j) * Bv j)) (sum-cong-≋ {q} row))
