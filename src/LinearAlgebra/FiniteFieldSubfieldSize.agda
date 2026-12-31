{-# OPTIONS --safe --without-K #-}
-- For d ∣ n the fixed field of x ↦ x^(q^d) in an extension K of degree n
-- over F_q has exactly q^d elements.
--
-- Put n = m·d, φ x = x^q, T x = x^(q^d) − x and S y = Σ_{j<m} y^(q^(jd)). T is additive
-- with kernel the fixed field of φ^d. The sum telescopes: S (T x) = x^(qⁿ) − x = 0. So
-- the image of T lies in the roots of S, of degree q^(n−d), and has at most
-- q^(n−d) elements. Since qⁿ = |im T|·|ker T|
-- (`LinearAlgebra.AdditiveKernelImage.card-image-kernel`), |ker T| ≥ q^d.
-- The kernel consists of roots of X^(q^d) − X, so |ker T| ≤ q^d
-- (`subfield-size`). No polynomial division is used.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997,
--   Theorem 2.6 (subfields of F_{qⁿ}) and Theorem 2.23 (trace). Mathlib:
--   `FiniteField.nonempty_algHom_iff_finrank_dvd` (related).
open import Data.Nat.Base using (ℕ)
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
open import LinearAlgebra.PrimeCharacteristic using (Characteristic)
module LinearAlgebra.FiniteFieldSubfieldSize {q n Q : ℕ}
  (E : Extension q n Q) (C : Characteristic E) where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _^_; _<_; _≤_)
import Data.Nat.Base
import Data.Nat.Properties as ℕP
open import Data.Nat.Divisibility using (_∣_)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (List; []; length; filter; allFin)
open import Data.List.Properties using (filter-≐)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-filter⁺; ∈-allFin)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (all-filter)
open import Data.List.Relation.Unary.AllPairs using (AllPairs)
open import Data.List.Relation.Unary.Unique.Propositional.Properties using (allFin⁺; filter⁺)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Algebra.Bundles using (CommutativeRing; AbelianGroup)
open Extension E
import LinearAlgebra.AdditiveKernelImage
open import LinearAlgebra.FrobeniusAdditive E C using (Φⁿ; Φⁿ-add; Φⁿ-zero; Φⁿ-power; Φᵈ; power-K≡^)
open import LinearAlgebra.FrobeniusEmbedding E using (power-K)
open import LinearAlgebra.FrobeniusFixedField E
  using (two-elements; 2≤q; xpow; eval-xpow; eval-X; coeff-xpow-self; coeff-xpow-above; coeff-X-high; neg-zero; roots-bound)
open import Algebra.Polynomial.Base field-K using (Poly; coeff; eval; _+ₚ_; -ₚ_; X)
import Algebra.Polynomial.Base field-K as P
open import Algebra.Polynomial.Degree field-K _≟_ using (Degree; degree-at)
open import Algebra.Polynomial.RationalReconstruction field-K _≟_ inverse-K nontrivial-K using (Below; below; vanish; degree-+)

import Data.Empty
private
  K-ring : CommutativeRing _ _
  K-ring = record { isCommutativeRing = field-K }
  module KR = CommutativeRing K-ring
  open import Algebra.Properties.Group (AbelianGroup.group KR.+-abelianGroup)
    using (inverseˡ-unique; x∙y⁻¹≈ε⇒x≈y)
  open import Algebra.Properties.CommutativeSemigroup
    (record { isCommutativeSemigroup = record { isSemigroup = KR.+-isSemigroup ; comm = KR.+-comm } })
    using (medial)
  open import Algebra.Properties.AbelianGroup KR.+-abelianGroup using (⁻¹-∙-comm)

  xpow-degree : ∀ k → Degree (xpow k) k
  xpow-degree k = degree-at (λ z → nontrivial-K (trans (sym (coeff-xpow-self k)) z)) (coeff-xpow-above k)

-- |Fix φ^d| = q^d for d ∣ n.
module Size (d : ℕ) (d∣n : d ∣ n) where

  private
    Φⁿ-neg : ∀ r x → Φⁿ r (-K x) ≡ -K Φⁿ r x
    Φⁿ-neg r x = inverseˡ-unique (Φⁿ r (-K x)) (Φⁿ r x)
      (trans (sym (Φⁿ-add r _ _)) (trans (cong (Φⁿ r) (KR.-‿inverseˡ x)) (Φⁿ-zero r)))

  private
    Φⁿ-comp : ∀ r s x → Φⁿ (r + s) x ≡ Φⁿ r (Φⁿ s x)
    Φⁿ-comp zero s x = refl
    Φⁿ-comp (suc r) s x = cong (Φⁿ 1) (Φⁿ-comp r s x)

  T : Fin Q → Fin Q
  T x = Φⁿ d x +K (-K x)

  T-add : ∀ x y → T (x +K y) ≡ T x +K T y
  T-add x y = trans (cong₂ _+K_ (Φⁿ-add d x y) (sym (⁻¹-∙-comm x y))) (medial _ _ _ _)

  private
    Φⁿ-power-K : ∀ r x → Φⁿ r x ≡ power-K (q ^ r) x
    Φⁿ-power-K r x = trans (Φⁿ-power r x) (sym (power-K≡^ (q ^ r) x))

    pw : ℕ → ℕ
    pw j = q ^ (j * d)

  S : ℕ → Poly
  S zero = []
  S (suc j) = xpow (pw j) +ₚ S j

  private
    eval-S-suc : ∀ j y → eval (S (suc j)) y ≡ Φⁿ (j * d) y +K eval (S j) y
    eval-S-suc j y = trans (P.eval-+ (xpow (pw j)) (S j) y)
      (cong (_+K eval (S j) y) (trans (eval-xpow (pw j) y) (sym (Φⁿ-power-K (j * d) y))))

    Φⁿ-T : ∀ r x → Φⁿ r (T x) ≡ Φⁿ (d + r) x +K (-K Φⁿ r x)
    Φⁿ-T r x = trans (Φⁿ-add r _ _) (cong₂ _+K_
      (trans (sym (Φⁿ-comp r d x)) (cong (λ s → Φⁿ s x) (ℕP.+-comm r d)))
      (Φⁿ-neg r x))

    -- (b − a) + (a − x) = b − x.
    cancel-middle : ∀ a b x → (b +K (-K a)) +K (a +K (-K x)) ≡ b +K (-K x)
    cancel-middle a b x = trans (KR.+-assoc b (-K a) _)
      (cong (b +K_) (trans (sym (KR.+-assoc (-K a) a (-K x)))
        (trans (cong (_+K (-K x)) (KR.-‿inverseˡ a)) (KR.+-identityˡ _))))

  -- Telescoping: S_j (T x) = x^(q^(jd)) − x.
  telescope : ∀ j x → eval (S j) (T x) ≡ Φⁿ (j * d) x +K (-K x)
  telescope zero x = sym (KR.-‿inverseʳ x)
  telescope (suc j) x = trans (eval-S-suc j (T x))
    (trans (cong₂ _+K_ (Φⁿ-T (j * d) x) (telescope j x))
      (cancel-middle (Φⁿ (j * d) x) (Φⁿ (d + j * d) x) x))

  private
    Φⁿ-n : ∀ x → Φⁿ n x ≡ x
    Φⁿ-n x = Φᵈ x

    telescope-n : ∀ m → n ≡ m * d → ∀ x → eval (S m) (T x) ≡ zeroK
    telescope-n m n≡ x = trans (telescope m x)
      (trans (cong (λ r → Φⁿ r x +K (-K x)) (sym n≡))
        (trans (cong (_+K (-K x)) (Φⁿ-n x)) (KR.-‿inverseʳ x)))

    -- n ≠ 0, as |K| = qⁿ has two distinct elements.
    n≢0 : n ≢ 0
    n≢0 n≡0 = absurd (subst (2 ≤_) (trans card-K (cong (q ^_) n≡0)) (two-elements oneK zeroK nontrivial-K))
      where
      absurd : 2 ≤ 1 → Data.Empty.⊥
      absurd (Data.Nat.Base.s≤s ())

    1≤d : ∀ m → n ≡ m * d → 1 ≤ d
    1≤d m n≡ = ℕP.n≢0⇒n>0 λ d≡0 → n≢0 (trans n≡ (trans (cong (m *_) d≡0) (ℕP.*-zeroʳ m)))

    1<q : 1 < q
    1<q = 2≤q

  private module Degrees (1≤d′ : 1 ≤ d) where

    pw-< : ∀ j → pw j < pw (suc j)
    pw-< j = ℕP.^-monoʳ-< q 1<q (ℕP.+-monoˡ-≤ (j * d) 1≤d′)

    S-below : ∀ j → Below (S j) (pw j)
    S-below zero = below λ _ _ → refl
    S-below (suc j) = below λ i le → trans (P.coeff-+ (xpow (pw j)) (S j) i)
      (trans (cong₂ _+K_ (coeff-xpow-above (pw j) i (ℕP.<-≤-trans (pw-< j) le))
                         (vanish (S-below j) i (ℕP.≤-trans (ℕP.<⇒≤ (pw-< j)) le)))
        (KR.+-identityˡ zeroK))

    S-degree : ∀ j → Degree (S (suc j)) (pw j)
    S-degree j = degree-+ (xpow-degree (pw j)) (S-below j)

    2≤q^d : 2 ≤ q ^ d
    2≤q^d = ℕP.≤-trans (ℕP.≤-reflexive (refl {x = 2}))
      (ℕP.≤-trans 2≤q (subst (_≤ q ^ d) (ℕP.*-identityʳ q) (ℕP.^-monoʳ-≤ q ⦃ q≢0 ⦄ 1≤d′)))
      where
      q≢0 = Data.Nat.Base.>-nonZero (ℕP.<⇒≤ 1<q)

    -- X^(q^d) − X.
    fixed-poly : Poly
    fixed-poly = xpow (q ^ d) +ₚ (-ₚ X)

    fixed-degree : Degree fixed-poly (q ^ d)
    fixed-degree = degree-+ (xpow-degree (q ^ d)) (below λ i le →
      trans (P.coeff-neg X i) (trans (cong -K_ (coeff-X-high i (ℕP.≤-trans 2≤q^d le))) neg-zero))

    fixed-root : ∀ x → Φⁿ d x ≡ x → eval fixed-poly x ≡ zeroK
    fixed-root x fx = trans (P.eval-+ (xpow (q ^ d)) (-ₚ X) x)
      (trans (cong₂ _+K_ (trans (eval-xpow (q ^ d) x) (trans (sym (Φⁿ-power-K d x)) fx))
          (trans (P.eval-neg X x) (cong -K_ (eval-X x))))
        (KR.-‿inverseʳ x))

  Fixed : Fin Q → Set
  Fixed x = Φⁿ d x ≡ x

  -- The elements of the fixed field.
  elements : List (Fin Q)
  elements = filter (λ x → Φⁿ d x ≟ x) (allFin Q)

  elements-distinct : AllPairs _≢_ elements
  elements-distinct = filter⁺ (λ x → Φⁿ d x ≟ x) (allFin⁺ Q)

  elements-fixed : All (Fixed) elements
  elements-fixed = all-filter (λ x → Φⁿ d x ≟ x) (allFin Q)

  elements-complete : ∀ x → Fixed x → x ∈ elements
  elements-complete x sx = ∈-filter⁺ (λ y → Φⁿ d y ≟ y) (∈-allFin x) sx

  private
    module KI = LinearAlgebra.AdditiveKernelImage KR.+-isGroup KR.+-isGroup T T-add

    kernel≡elements : KI.kernel ≡ elements
    kernel≡elements = filter-≐ (λ x → T x ≟ zeroK) (λ x → Φⁿ d x ≟ x)
      ((λ {x} → x∙y⁻¹≈ε⇒x≈y (Φⁿ d x) x) ,
       (λ {x} fx → trans (cong (_+K (-K x)) fx) (KR.-‿inverseʳ x)))
      (allFin Q)

    size : ∀ m → n ≡ m * d → length elements ≡ q ^ d
    size zero n≡ = Data.Empty.⊥-elim (n≢0 n≡)
    size (suc j) n≡ = ℕP.≤-antisym upper lower
      where
      open Degrees (1≤d (suc j) n≡)

      upper : length elements ≤ q ^ d
      upper = roots-bound elements fixed-degree elements-distinct
        (All.map (λ {x} sx → fixed-root x sx) elements-fixed)

      image-bound : length KI.image ≤ pw j
      image-bound = roots-bound KI.image (S-degree j) KI.image-distinct
        (All.map (λ { {y} (x , Tx≡y) → trans (cong (eval (S (suc j))) (sym Tx≡y)) (telescope-n (suc j) n≡ x) })
          KI.image-preimages)

      split : Q ≡ pw j * q ^ d
      split = trans card-K (trans (cong (q ^_) (trans n≡ (ℕP.+-comm d (j * d)))) (ℕP.^-distribˡ-+-* q (j * d) d))

      lower : q ^ d ≤ length elements
      lower = ℕP.*-cancelˡ-≤ (pw j) ⦃ ℕP.m^n≢0 q (j * d) ⦃ Data.Nat.Base.>-nonZero (ℕP.<⇒≤ 1<q) ⦄ ⦄
        (ℕP.≤-trans (ℕP.≤-reflexive (trans (sym split)
            (trans KI.card-image-kernel (cong (λ xs → length KI.image * length xs) kernel≡elements))))
          (ℕP.*-monoˡ-≤ (length elements) image-bound))

  -- |Fix φ^d| = q^d.
  subfield-size : length elements ≡ q ^ d
  subfield-size = size (_∣_.quotient d∣n) (_∣_.equality d∣n)
