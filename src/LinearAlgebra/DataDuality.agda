{-# OPTIONS --safe --without-K #-}
-- Equality half of the multiplicity-code duality for arbitrary `PairingData.Data` (a product of heterogeneous variables).
-- Same argument as `TensorDuality.power-dual`, with all Kronecker bookkeeping already inside `_⊗D_`:
-- if the functional c on jets (index Fin q) vanishes on all jets of level < k, then c = M·J·u with u supported on level ≤ T − k.
open import Algebra.Bundles using (CommutativeRing)
module LinearAlgebra.DataDuality {c ℓr} (R : CommutativeRing c ℓr) where

open CommutativeRing R using (Carrier; _≈_; _*_; 0#; refl; sym; trans; semiring; zeroʳ; zeroˡ; *-comm; *-assoc)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _·_; _≋_; I; _ᵀ; ∑-comm; delta-left; delta-right; ·-assoc; *-distribˡ-sum; *-distribʳ-sum; ≋-sym; ≋-trans)
open import LinearAlgebra.LevelTriangular R using (level-injective-below)
open import LinearAlgebra.PowerFootprint R using (mulVec; assoc-vec; sum-zeros)
open import LinearAlgebra.PairingData R
open import Data.Nat.Base as ℕ using (ℕ; _<_; _≤_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin)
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
