{-# OPTIONS --safe --without-K #-}
-- Equality half of the multiplicity-code duality, any number n of variables (Kronecker powers).
-- Data on Fin m (one variable): J (jets of monomials) with right inverse N, weights M, Hankel matrix H = Jᵀ M J (`Factor`),
-- a matrix R and K = H·R with K lower-triangular for the degree δ and a right inverse G, R vanishing off the anti-diagonal
-- δ e + δ f = T.  (Instance: δ e = e, T = D − 1, R = reversal permutation, K e f = Λ X^{e + D−1−f}: zero for e < f and 1 on the diagonal.)
-- Theorem `power-dual`: let c be a functional on n-variable jets (index Fin (m ^ n)) vanishing on the jets of every monomial of
-- total degree < k.  Then c = M^{⊗n} · J^{⊗n} · u for a coefficient array u supported on total degree ≤ nT − k.
-- Proof: y = (J^⊗n)ᵀ c vanishes below degree k; w = G^⊗n y solves K^⊗n w = y and vanishes below k (level-triangularity);
-- u = R^⊗n w has H^⊗n u = y and is supported above-degree-free because R^⊗n only pairs levels summing to nT;
-- then (J^⊗n)ᵀ (c − M^⊗n J^⊗n u) = 0 and J^⊗n has a right inverse.
open import Algebra.Bundles using (CommutativeRing)
import Level
module LinearAlgebra.TensorDuality {c ℓr} (R : CommutativeRing c ℓr) where

open CommutativeRing R using (Carrier; _≈_; _*_; _+_; 0#; 1#; refl; sym; trans; semiring; commutativeSemiring; zeroʳ; zeroˡ)
  renaming (*-cong to *-cong; +-cong to +-cong′)
open import Matrix.Base semiring using (Matrix; sum; sum-cong-≋; _·_; _≋_; I; _ᵀ; ∑-comm; delta-left; delta-right; ·-assoc; *-distribˡ-sum; *-distribʳ-sum; ≋-sym; ≋-trans; ≋-refl; ·-cong)
open import Matrix.Kronecker commutativeSemiring using (power; power-mul; power-cong; ⊗-cong)
open import LinearAlgebra.LevelTriangular R using (Triangular; DiagonalInjective)
open import LinearAlgebra.LevelTriangularPower R
open import LinearAlgebra.PowerFootprint R using (mulVec; assoc-vec; sum-zeros; power-I)
open import LinearAlgebra.TensorPairing R using (Factor; power-factor; swap-middle)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; _^_; _∸_)
import Data.Nat.Properties as NP
open import Data.Fin.Base using (Fin; remQuot)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as ≡

-- Sparsity of R^⊗n: only index pairs of total level n·T.
power-sparse : ∀ {m} {Rm : Matrix m m} {δ T} → (∀ e f → δ e ℕ.+ δ f ≡.≢ T → Rm e f ≈ 0#) →
  ∀ n e f → powerLevel δ n e ℕ.+ powerLevel δ n f ≡.≢ n ℕ.* T → power n Rm e f ≈ 0#
power-sparse sp zero e f ne = ⊥-elim (ne ≡.refl)
power-sparse {m} {Rm} {δ} {T} sp (suc n) x y ne = by (δ i ℕ.+ δ j NP.≟ T)
  where
  i = proj₁ (remQuot {m} (m ^ n) x)
  k = proj₂ (remQuot {m} (m ^ n) x)
  j = proj₁ (remQuot {m} (m ^ n) y)
  l = proj₂ (remQuot {m} (m ^ n) y)
  by : Dec (δ i ℕ.+ δ j ≡.≡ T) → Rm i j * power n Rm k l ≈ 0#
  by (no ¬e) = trans (*-cong (sp i j ¬e) refl) (zeroˡ _)
  by (yes e) = trans (*-cong refl (power-sparse sp n k l (λ e′ → ne (≡.trans (swap-middle (δ i) (powerLevel δ n k) (δ j) (powerLevel δ n l))
      (≡.cong₂ ℕ._+_ e e′))))) (zeroʳ _)

module _ {m : ℕ} (J N M H K G Rm : Matrix m m) (δ : Fin m → ℕ) (T : ℕ)
         (fac : Factor J M H) (JN : J · N ≋ I) (KR : K ≋ H · Rm) (KG : K · G ≋ I)
         (tK : Triangular K δ) (dK : ∀ L → DiagonalInjective K δ L)
         (Rsp : ∀ e f → δ e ℕ.+ δ f ≡.≢ T → Rm e f ≈ 0#) where

  -- The functional c on jets, as a coefficient functional:  y e = Σ_ρ c ρ · J^⊗n ρ e.
  coeffs : ∀ n → (Fin (m ^ n) → Carrier) → Fin (m ^ n) → Carrier
  coeffs n c e = sum {m ^ n} (λ ρ → c ρ * power n J ρ e)

  power-dual : ∀ n k → k ≤ n ℕ.* T → ∀ (c : Fin (m ^ n) → Carrier) →
    (∀ e → powerLevel δ n e < k → coeffs n c e ≈ 0#) →
    Σ (Fin (m ^ n) → Carrier) λ u → (∀ e → n ℕ.* T ∸ k < powerLevel δ n e → u e ≈ 0#) ×
      ∀ ρ → c ρ ≈ mulVec (power n M) (mulVec (power n J) u) ρ
  power-dual n k k≤ c ann = u , u-supp , rep
    where
    y = coeffs n c
    Gn = power n G
    Kn = power n K
    w = mulVec Gn y
    Kw : ∀ e → sum {m ^ n} (λ κ → Kn e κ * w κ) ≈ y e
    Kw e = trans (assoc-vec Kn Gn y e) (trans (sum-cong-≋ {m ^ n} (λ j → *-cong (≋-trans (≋-sym (power-mul n K G)) (≋-trans (power-cong n KG) (power-I n)) e j) refl)) (delta-left e y))
    w-low : ∀ κ → powerLevel δ n κ < k → w κ ≈ 0#
    w-low = power-injective-below δ K n tK k (λ L _ → dK L) w (λ e lt → trans (Kw e) (ann e lt))
    u = mulVec (power n Rm) w
    u-supp : ∀ e → n ℕ.* T ∸ k < powerLevel δ n e → u e ≈ 0#
    u-supp e gt = sum-zeros _ (λ f → term f (powerLevel δ n f NP.<? k))
      where
      term : ∀ f → Dec (powerLevel δ n f < k) → power n Rm e f * w f ≈ 0#
      term f (yes lt) = trans (*-cong refl (w-low f lt)) (zeroʳ _)
      term f (no ¬lt) = trans (*-cong (power-sparse Rsp n e f neq) refl) (zeroˡ _)
        where
        strict : n ℕ.* T < powerLevel δ n e ℕ.+ powerLevel δ n f
        strict = NP.≤-<-trans (NP.≤-reflexive (≡.sym (NP.m∸n+n≡m k≤))) (NP.+-mono-<-≤ gt (NP.≮⇒≥ ¬lt))
        neq : powerLevel δ n e ℕ.+ powerLevel δ n f ≡.≢ n ℕ.* T
        neq eq = NP.<⇒≢ strict (≡.sym eq)

    -- Σ_ρ v ρ · Jⁿ ρ e against the right inverse Nⁿ recovers v.
    Jn = power n J
    Nn = power n N
    JNn : Jn · Nn ≋ I
    JNn = ≋-trans (≋-sym (power-mul n J N)) (≋-trans (power-cong n JN) (power-I n))
    recover : ∀ (v : Fin (m ^ n) → Carrier) σ → v σ ≈ sum {m ^ n} (λ e → coeffs n v e * Nn e σ)
    recover v σ = trans (sym (delta-right σ v))
      (trans (sum-cong-≋ {m ^ n} (λ ρ → *-cong refl (sym (JNn ρ σ))))
        (trans (sum-cong-≋ {m ^ n} (λ ρ → *-distribˡ-sum {m ^ n} (v ρ) (λ e → Jn ρ e * Nn e σ)))
          (trans (∑-comm {m ^ n} {m ^ n} (λ ρ e → v ρ * (Jn ρ e * Nn e σ)))
            (sum-cong-≋ {m ^ n} (λ e → trans (sum-cong-≋ {m ^ n} (λ ρ → sym (CommutativeRing.*-assoc R _ _ _)))
              (sym (*-distribʳ-sum {m ^ n} (Nn e σ) (λ ρ → v ρ * Jn ρ e))))))))

    Mn = power n M
    Hn = power n H
    Rn = power n Rm
    t = mulVec Jn u
    z = mulVec Mn t

    KHR : Kn ≋ Hn · Rn
    KHR = ≋-trans (power-cong n KR) (power-mul n H Rm)

    Hu : ∀ e → mulVec Hn u e ≈ y e
    Hu e = trans (assoc-vec Hn Rn w e) (trans (sum-cong-≋ {m ^ n} (λ j → *-cong (≋-sym KHR e j) refl)) (Kw e))

    Jt = power n J ᵀ

    cz : ∀ e → coeffs n z e ≈ y e
    cz e = trans (sum-cong-≋ {m ^ n} (λ ρ → CommutativeRing.*-comm R _ _))
      (trans (assoc-vec Jt Mn t e)
        (trans (assoc-vec (Jt · Mn) Jn u e)
          (trans (sum-cong-≋ {m ^ n} (λ j → *-cong (·-assoc Jt Mn Jn e j) refl))
            (trans (sum-cong-≋ {m ^ n} (λ j → *-cong (≋-sym (power-factor n fac) e j) refl)) (Hu e)))))

    rep : ∀ ρ → c ρ ≈ mulVec (power n M) (mulVec (power n J) u) ρ
    rep ρ = trans (recover c ρ) (trans (sum-cong-≋ {m ^ n} (λ e → *-cong (sym (cz e)) refl)) (sym (recover z ρ)))
