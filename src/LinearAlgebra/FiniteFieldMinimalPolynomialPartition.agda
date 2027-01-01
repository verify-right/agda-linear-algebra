{-# OPTIONS --safe --without-K #-}
-- The partition of F_{qⁿ} by minimal polynomial over F_q.
--
-- Let F = F_q and K = F_q[X]/(g) = F_{qⁿ}, n = suc eg, with g irreducible. For a monic irreducible π ∈ F[X]
-- write mapP π for its image in K[X].
--   * `unique-root`: two monic irreducible π, π′ with a common root x ∈ K are equal. If π ∤ π′, then
--     `MonogenicField.field-inverse` gives b with bπ′ ≡ 1 (mod π); mapping to K[X] and evaluating at x gives 1 = 0.
--     If π ∣ π′ then π′ ≈ π by `MonicFactor.assoc-MI`.
--   * `point-count`: Σ_{x∈K} [mapP π (x) = 0] = deg π · [deg π ∣ n] (`FiniteFieldIrreducibleRoots`).
--   * `exactly-one`: for every x ∈ K, Σ_π [π irreducible]·[mapP π (x) = 0] = 1, the sum running over monic
--     π of degree at most n. Each summand is at most 1 by `unique-root`, so the sum over x ∈ K is at most |K| = qⁿ.
--     It equals Σ_π [π irreducible]·deg π·[deg π ∣ n] = qⁿ by Gauss's identity (`MonicGauss.gauss-identity`),
--     so no term is smaller (`FiniteSumPartition.squeeze`).
--   * `sum-by-minimal-polynomial`: for every function φ on K with values in a commutative monoid,
--     Σ_{x∈K} φ(x) = Σ_π Σ_{x : mapP π (x) = 0} φ(x), over monic irreducible π.
--     A root of an irreducible of degree d exists only if d ∣ n, so the outer sum is over degrees dividing n.
-- Reference: R. Lidl and H. Niederreiter, Finite Fields, 2nd ed., 1997, Theorem 2.14 (roots of an irreducible
--   polynomial) and Theorem 3.25 (Gauss's count of monic irreducibles). The decomposition of K into the sets of
--   roots of minimal polynomials is the conjugacy-class decomposition of F_{qⁿ} over F_q.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc; _^_; _≤_)
open import Relation.Binary.PropositionalEquality using (subst)
open import Data.Nat.Divisibility using (_∣_; _∣?_)
open import Data.Nat.Primality using (Prime)
open import Data.Fin.Base using (Fin; toℕ)
import Data.Fin.Properties as FinP
open import Data.Product.Base using (∃; Σ; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
import Data.List.Relation.Unary.All as All
import Data.Nat.Properties as ℕP
import LinearAlgebra.FiniteFieldTower as FFT
open import LinearAlgebra.FiniteFieldTowerExtension using (module TowerExtension)
open import Algebra.Properties.Monoid.Sum ℕP.+-0-monoid using (sum)
open import Algebra.FinSumSupport ℕP.+-0-monoid using (sum-zeros)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using (sum-cong-≗)
open import LinearAlgebra.FiniteSumPartition
  using (ind; ind-yes; ind-no; ind-true; ind≤1; squeeze; nested-sum≤1; count-list; sum-mul; module Partition)

module LinearAlgebra.FiniteFieldMinimalPolynomialPartition {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isFieldF : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverseF : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0F : 𝟙 ≢ 𝟘)
  (g : List (Fin q)) (eg : ℕ) (J : FFT.Irreducible isFieldF inverseF 1≢0F g eg)
  (p r : ℕ) (prime : Prime p) (card-F : q ≡ p ^ r)
  where

open TowerExtension isFieldF inverseF 1≢0F g eg J using (multF)

module TG = FFT.Tower isFieldF inverseF 1≢0F g eg J
import LinearAlgebra.FiniteFieldBaseChange isFieldF inverseF 1≢0F g eg J as BC
import Algebra.Polynomial.Base isFieldF as PF
import Algebra.Polynomial.Base TG.isField as PK
import Algebra.Polynomial.MonogenicField isFieldF FinP._≟_ inverseF as MF
import Algebra.Polynomial.MonicFactor isFieldF FinP._≟_ inverseF 1≢0F as MFac
open MFac using (monic-degree)
open MFac.Search (λ x → x) (λ x → x) (λ _ → refl) using (monicAt; factor-of; assoc-MI)
open import Algebra.Polynomial.MonicMultiples isFieldF FinP._≟_ inverseF 1≢0F (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (monicAt-of; index-monicAt)
  renaming (ind to indPA)
open import Algebra.Polynomial.MonicCount isFieldF FinP._≟_ inverseF using (index-respects; MonicOf)
open import Algebra.Polynomial.MonicIrreducible isFieldF FinP._≟_ inverseF 1≢0F (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (irrInd-irr)
open import Algebra.Polynomial.MonicDivisorSum isFieldF FinP._≟_ inverseF 1≢0F (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (irrI)
open import Algebra.Polynomial.MonicGauss isFieldF FinP._≟_ inverseF 1≢0F {q = q} (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl)
  using (gauss-identity; irrI-01)
open import Algebra.Polynomial.Degree isFieldF FinP._≟_ using (degree-unique; degree-cong)
open import Algebra.Polynomial.Congruence isFieldF using (_≈[_]_)
open PF using (_≈ₚ_; _*ₚ_; _+ₚ_; -ₚ_; const; 1#)

------------------------------------------------------------------------
-- The roots of the monic polynomial with index i among those of degree suc e.

-- The image of π = monicAt (suc e) i has the root x.
Root : ∀ e → Fin (q ^ suc e) → TG.K → Set
Root e i x = PK.eval (BC.mapP (monicAt (suc e) i)) x ≡ TG.0K

root? : ∀ e i x → Dec (Root e i x)
root? e i x = PK.eval (BC.mapP (monicAt (suc e) i)) x FinP.≟ TG.0K

-- 1 if π is irreducible and x is a root of its image, else 0.
weight : ∀ e → Fin (q ^ suc e) → TG.K → ℕ
weight e i x = irrI e i ℕ.* ind (root? e i x)

------------------------------------------------------------------------
-- (a) Distinct monic irreducibles have no common root.

private
  -- Evaluation at x of the image of a polynomial in F[X].
  ev : TG.K → PF.Poly → TG.K
  ev x P = PK.eval (BC.mapP P) x

  module KR = IsCommutativeRing TG.isField

  ev-* : ∀ x P Q → ev x (P *ₚ Q) ≡ ev x P TG.*K ev x Q
  ev-* x P Q = trans (PK.eval-cong x (BC.map-* P Q)) (PK.eval-* (BC.mapP P) (BC.mapP Q) x)

  -- If π ∣ bπ′ − 1 and both π and π′ vanish at x, then 1 = 0 in K.
  no-bezout : ∀ {π π′ b} x → ev x π ≡ TG.0K → ev x π′ ≡ TG.0K → b *ₚ π′ ≈[ π ] const 1# → ⊥
  no-bezout {π} {π′} {b} x zπ zπ′ cong-1 = TG.nontrivial one≡zero
    where
    open _≈[_]_ cong-1 using (difference)
    c = PF._∣_.quotient difference
    eq = PF._∣_.equation difference
    -- ev x (bπ′ + (−1)) = 0, from the divisibility by π.
    lhs≡0 : ev x (b *ₚ π′ +ₚ (-ₚ const 1#)) ≡ TG.0K
    lhs≡0 = trans (PK.eval-cong x (BC.map-cong eq))
      (trans (ev-* x c π) (trans (cong (ev x c TG.*K_) zπ) (KR.zeroʳ (ev x c))))
    -- ... and it equals −1.
    neg-one : ev x (-ₚ const 1#) ≡ TG.-K TG.1K
    neg-one = trans (PK.eval-cong x (BC.map-neg (const 1#)))
      (trans (PK.eval-neg (BC.mapP (const 1#)) x)
        (cong TG.-K_ (trans (PK.eval-cong x (BC.map-const 1#)) (PK.eval-const (TG.embed 1#) x))))
    lhs≡-1 : ev x (b *ₚ π′ +ₚ (-ₚ const 1#)) ≡ TG.-K TG.1K
    lhs≡-1 = trans (PK.eval-cong x (BC.map-+ (b *ₚ π′) (-ₚ const 1#)))
      (trans (PK.eval-+ (BC.mapP (b *ₚ π′)) (BC.mapP (-ₚ const 1#)) x)
        (trans (cong₂ TG._+K_ (trans (ev-* x b π′) (trans (cong (ev x b TG.*K_) zπ′) (KR.zeroʳ (ev x b)))) neg-one)
          (KR.+-identityˡ _)))
    neg≡0 : TG.-K TG.1K ≡ TG.0K
    neg≡0 = trans (sym lhs≡-1) lhs≡0
    one≡zero : TG.1K ≡ TG.0K
    one≡zero = trans (sym (KR.+-identityʳ TG.1K))
      (trans (cong (TG._+K_ TG.1K) (sym neg≡0)) (KR.-‿inverseʳ TG.1K))

-- Roots of distinct irreducibles: a common root forces the polynomials to agree.
private
  same-by-divides : ∀ {π π′ d d′} → MF.Irreducible π d → MonicOf π (suc d) → MF.Irreducible π′ d′ → MonicOf π′ (suc d′) → ∀ x →
    ev x π ≡ TG.0K → ev x π′ ≡ TG.0K → Dec (π PF.∣ π′) → π ≈ₚ π′
  same-by-divides I M I′ M′ x z z′ (yes d) = PF.≈-sym (assoc-MI I M (factor-of I′ M′) d)
  same-by-divides {π} {π′} I M I′ M′ x z z′ (no ¬d) = ⊥-elim (no-bezout {π} {π′} {proj₁ (MF.field-inverse I ¬d)} x z z′ (proj₂ (MF.field-inverse I ¬d)))

-- Two irreducible monic polynomials with index (e, i), (e′, i′) and a common root are equal, and then the indices agree.
unique-root : ∀ e i e′ i′ x → MF.Irreducible (monicAt (suc e) i) e → MF.Irreducible (monicAt (suc e′) i′) e′ →
  Root e i x → Root e′ i′ x → monicAt (suc e) i ≈ₚ monicAt (suc e′) i′
unique-root e i e′ i′ x I I′ z z′ = same-by-divides I (monicAt-of (suc e) i) I′ (monicAt-of (suc e′) i′) x z z′
  (MF.divides? (monicAt (suc e) i) (monicAt (suc e′) i′) (MF.Irreducible.f-degree I))

unique-degree : ∀ e i e′ i′ → MF.Irreducible (monicAt (suc e) i) e → monicAt (suc e) i ≈ₚ monicAt (suc e′) i′ → e ≡ e′
unique-degree e i e′ i′ I eq = ℕP.suc-injective
  (degree-unique (degree-cong eq (MF.Irreducible.f-degree I)) (monic-degree (monicAt-of (suc e′) i′)))

-- Equal polynomials of equal degree have equal indices.
unique-index : ∀ e i i′ → monicAt (suc e) i ≈ₚ monicAt (suc e) i′ → i ≡ i′
unique-index e i i′ eq = trans (sym (index-monicAt (suc e) i))
  (trans (index-respects (λ x → x) (λ x → x) (λ _ → refl) (λ _ → refl) (monicAt-of (suc e) i) (monicAt-of (suc e) i′) eq) (index-monicAt (suc e) i′))

------------------------------------------------------------------------
-- (b) The number of roots of each irreducible.

module PerPi (char-F : multF p 𝟙 ≡ 𝟘) (e : ℕ) (i : Fin (q ^ suc e)) (I : MF.Irreducible (monicAt (suc e) i) e) where
  import LinearAlgebra.FiniteFieldIrreducibleRoots isFieldF inverseF 1≢0F (monicAt (suc e) i) e I g eg J p r prime card-F as IR

  -- The d roots are listed once each when d ∣ n. The list bridges to the count of the indicator.
  count-yes : suc e ∣ suc eg → sum (λ x → ind (root? e i x)) ≡ suc e
  count-yes d∣n = trans (count-list L distinct (λ x → ind (root? e i x))
      (λ x mem → ind-yes (root? e i x) (All.lookup all-roots mem))
      (λ x non → ind-no (root? e i x) (λ rt → non (complete x rt))))
    len
    where
    roots = IR.roots-exactly char-F d∣n
    L = proj₁ roots
    distinct = proj₁ (proj₂ roots)
    all-roots = proj₁ (proj₂ (proj₂ roots))
    complete = proj₁ (proj₂ (proj₂ (proj₂ roots)))
    len = proj₂ (proj₂ (proj₂ (proj₂ roots)))

  count-no : ¬ (suc e ∣ suc eg) → sum (λ x → ind (root? e i x)) ≡ 0
  count-no ¬d = sum-zeros (λ x → ind (root? e i x)) (λ x → ind-no (root? e i x) (IR.no-roots char-F ¬d x))

  -- Σ_x [mapP π (x) = 0] = deg π · [deg π ∣ n] (Lidl–Niederreiter, Theorem 2.14).
  point-count : (d : Dec (suc e ∣ suc eg)) → sum (λ x → ind (root? e i x)) ≡ suc e ℕ.* indPA d
  point-count (yes d∣n) = trans (count-yes d∣n) (sym (ℕP.*-identityʳ (suc e)))
  point-count (no ¬d) = trans (count-no ¬d) (sym (ℕP.*-zeroʳ (suc e)))

------------------------------------------------------------------------
-- (c) Every element of K is a root of exactly one monic irreducible.

module _ (char-F : multF p 𝟙 ≡ 𝟘) where

  -- Σ_x weight e i x = [π irreducible] · deg π · [deg π ∣ n].
  weight-count : ∀ e i → sum (λ x → weight e i x) ≡ irrI e i ℕ.* (suc e ℕ.* indPA (suc e ∣? suc eg))
  weight-count e i = trans (sum-mul (irrI e i) (λ x → ind (root? e i x))) (cases (irrI-01 e i))
    where
    cases : irrI e i ≡ 0 ⊎ irrI e i ≡ 1 → irrI e i ℕ.* sum (λ x → ind (root? e i x)) ≡ irrI e i ℕ.* (suc e ℕ.* indPA (suc e ∣? suc eg))
    cases (inj₁ z) = trans (cong (λ a → a ℕ.* sum (λ x → ind (root? e i x))) z)
      (sym (cong (λ a → a ℕ.* (suc e ℕ.* indPA (suc e ∣? suc eg))) z))
    cases (inj₂ o) = cong (irrI e i ℕ.*_) (PerPi.point-count char-F e i (irrInd-irr e i o) (suc e ∣? suc eg))

  -- Σ_x Σ_π weight = Σ_{d ∣ n} d·I_d = |K| (Gauss).
  total : sum (λ (x : TG.K) → sum (λ (e : Fin (suc eg)) → sum (λ (i : Fin (q ^ suc (toℕ e))) → weight (toℕ e) i x))) ≡ q ^ suc eg
  total = trans (PN.sum-swap {suc eg} {λ e → q ^ suc (toℕ e)} {q ^ suc eg} (λ e i x → weight (toℕ e) i x))
    (trans (sum-cong-≗-2 (λ e i → weight-count (toℕ e) i)) (gauss-identity eg))
    where
    module PN = Partition ℕP.+-0-commutativeMonoid
    sum-cong-≗-2 : (h : ∀ e i → sum (λ x → weight (toℕ e) i x) ≡ irrI (toℕ e) i ℕ.* (suc (toℕ e) ℕ.* indPA (suc (toℕ e) ∣? suc eg))) →
      sum (λ (e : Fin (suc eg)) → sum (λ (i : Fin (q ^ suc (toℕ e))) → sum (λ (x : TG.K) → weight (toℕ e) i x))) ≡
      sum (λ (e : Fin (suc eg)) → sum (λ (i : Fin (q ^ suc (toℕ e))) → irrI (toℕ e) i ℕ.* (suc (toℕ e) ℕ.* indPA (suc (toℕ e) ∣? suc eg))))
    sum-cong-≗-2 h = sum-cong-≗ {suc eg} (λ e → sum-cong-≗ {q ^ suc (toℕ e)} (h e))

  ----------------------------------------------------------------------
  -- Each summand is at most 1, and at most one is 1.

  weight≤1 : ∀ e i x → weight e i x ≤ 1
  weight≤1 e i x = go (irrI-01 e i)
    where
    go : irrI e i ≡ 0 ⊎ irrI e i ≡ 1 → weight e i x ≤ 1
    go (inj₁ z) = subst (λ a → a ℕ.* ind (root? e i x) ≤ 1) (sym z) ℕ.z≤n
    go (inj₂ o) = subst (λ a → a ℕ.* ind (root? e i x) ≤ 1) (sym o)
      (subst (_≤ 1) (sym (ℕP.*-identityˡ (ind (root? e i x)))) (ind≤1 (root? e i x)))

  -- A weight equal to 1 means π is irreducible and x is a root.
  weight-one : ∀ e i x → weight e i x ≡ 1 → MF.Irreducible (monicAt (suc e) i) e × Root e i x
  weight-one e i x w = irrInd-irr e i (ℕP.m*n≡1⇒m≡1 (irrI e i) (ind (root? e i x)) w) , ind-true (root? e i x) (ℕP.m*n≡1⇒n≡1 (irrI e i) (ind (root? e i x)) w)

  U1 : ∀ x (e : Fin (suc eg)) i e′ i′ → weight (toℕ e) i x ≡ 1 → weight (toℕ e′) i′ x ≡ 1 → e ≡ e′
  U1 x e i e′ i′ w w′ = FinP.toℕ-injective (unique-degree (toℕ e) i (toℕ e′) i′ (proj₁ a)
    (unique-root (toℕ e) i (toℕ e′) i′ x (proj₁ a) (proj₁ b) (proj₂ a) (proj₂ b)))
    where
    a = weight-one (toℕ e) i x w
    b = weight-one (toℕ e′) i′ x w′

  U2 : ∀ x (e : Fin (suc eg)) i i′ → weight (toℕ e) i x ≡ 1 → weight (toℕ e) i′ x ≡ 1 → i ≡ i′
  U2 x e i i′ w w′ = unique-index (toℕ e) i i′
    (unique-root (toℕ e) i (toℕ e) i′ x (proj₁ a) (proj₁ b) (proj₂ a) (proj₂ b))
    where
    a = weight-one (toℕ e) i x w
    b = weight-one (toℕ e) i′ x w′

  at-most-one : ∀ x → sum (λ (e : Fin (suc eg)) → sum (λ (i : Fin (q ^ suc (toℕ e))) → weight (toℕ e) i x)) ≤ 1
  at-most-one x = nested-sum≤1 {S = λ e → q ^ suc (toℕ e)} (λ e i → weight (toℕ e) i x)
    (λ e i → weight≤1 (toℕ e) i x) (U1 x) (U2 x)

  -- Every x ∈ K is a root of exactly one monic irreducible polynomial of degree at most n.
  exactly-one : ∀ x → sum (λ (e : Fin (suc eg)) → sum (λ (i : Fin (q ^ suc (toℕ e))) → weight (toℕ e) i x)) ≡ 1
  exactly-one = squeeze {n = q ^ suc eg} (λ (x : TG.K) → sum (λ (e : Fin (suc eg)) → sum (λ (i : Fin (q ^ suc (toℕ e))) → weight (toℕ e) i x))) at-most-one total

  -- Σ_{x ∈ K} φ(x) = Σ_π Σ_{x : π(x) = 0} φ(x), the outer sum over monic irreducible π.
  module _ {c ℓ} (M : CommutativeMonoid c ℓ) where
    open Partition M using (∑; _≈_; _•_)

    sum-by-minimal-polynomial : ∀ (φ : TG.K → CommutativeMonoid.Carrier M) →
      ∑ φ ≈ ∑ (λ (e : Fin (suc eg)) → ∑ (λ (i : Fin (q ^ suc (toℕ e))) → ∑ (λ x → weight (toℕ e) i x • φ x)))
    sum-by-minimal-polynomial φ = Partition.partition M {suc eg} {λ e → q ^ suc (toℕ e)} {q ^ suc eg} (λ e i x → weight (toℕ e) i x) φ exactly-one
