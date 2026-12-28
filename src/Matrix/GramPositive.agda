{-# OPTIONS --safe --without-K #-}
-- BC-8: det(BᵀB) is a sum of squared maximal minors, hence nonnegative, and it is
-- nonzero exactly when some r × r minor of B (B : n × r) is nonzero (B has full column rank).
--   gram-det-nonneg   : Nn (det (BᵀB))
--   gram-det-nonzero  : det (B[p,·]) ≉ 0 for some row selection p → det (BᵀB) ≉ 0, in fact Nn and ≉ 0
--   gram-det-zero     : every r × r minor vanishes → det (BᵀB) ≈ 0
--   gram-det-cancel   : full column rank → Cancel (det (BᵀB))  (the hypothesis of `Matrix.GramProjector`)
-- The ring only needs a `SquareOrder`: a nonnegativity predicate closed under sums, containing
-- squares, with x + y ≈ 0 ⇒ x ≈ 0 for nonnegative x, y, and no zero divisors.
-- Instances ℤ and ℚ: `Matrix.GramPositiveInstances`.
-- Method: Cauchy–Binet in the Gram form `Matrix.GramDeterminant.gram`, det(BᵀB) = Σ_S det(B_S)²
--   over increasing S; a nonzero minor at an arbitrary row selection p gives a nonzero one at
--   `sort p` because the minor is alternating in p.
-- Reference: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea, 1959, Ch. I §2.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.GramPositive {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (Level; _⊔_) renaming (suc to lsuc)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Fin.Base as Fin
open Fin using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; tabulate)
open import Data.Vec.Properties using (lookup-map; lookup∘tabulate; tabulate∘lookup)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; yes; no)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Matrix.Base semiring using (Matrix; _ᵀ; _·_; _≋_)
open import Matrix.Determinant R
open import Matrix.Determinant.Sign R using (Increasing; increasing?; sort; sort-alternating; sort-classify; ε; ε-repeated)
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Matrix.CauchyBinet R using (increasing-weight; restrict)
open import Matrix.GramDeterminant R using (transposed) renaming (gram to gram-minors)
open import Algebra.Alternating R using (alt-map)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_)
open import Matrix.GramProjector R using (gram; gram-det; Cancel)

private
  variable n r : ℕ

------------------------------------------------------------------------
-- Ordered rings: only what the argument uses.

record SquareOrder (p : Level) : Set (c ⊔ ℓ ⊔ lsuc p) where
  field
    Nn : Carrier → Set p
    Nn-cong : ∀ {x y} → x ≈ y → Nn x → Nn y
    nn-0 : Nn 0#
    nn-+ : ∀ {x y} → Nn x → Nn y → Nn (x + y)
    nn-square : ∀ x → Nn (x * x)
    nn-+-zero : ∀ {x y} → Nn x → Nn y → x + y ≈ 0# → x ≈ 0#
    no-zero-divisors : ∀ {x y} → x * y ≈ 0# → x ≈ 0# ⊎ y ≈ 0#

module WithOrder {p} (O : SquareOrder p) where
  open SquareOrder O

  -- Nonnegative sums vanish only termwise.
  nn-sum : ∀ k (f : Fin k → Carrier) → (∀ i → Nn (f i)) → Nn (sum f)
  nn-sum zero f nn = nn-0
  nn-sum (suc k) f nn = nn-+ (nn Fin.zero) (nn-sum k (λ i → f (Fin.suc i)) (λ i → nn (Fin.suc i)))

  nn-box : ∀ {m} d (F : Vec (Fin m) d → Carrier) → (∀ v → Nn (F v)) → Nn (box F)
  nn-box zero F nn = nn []
  nn-box (suc d) F nn = nn-sum _ _ (λ a → nn-box d _ (λ v → nn (a ∷ v)))

  sum-zero⇒ : ∀ k (f : Fin k → Carrier) → (∀ i → Nn (f i)) → sum f ≈ 0# → ∀ i → f i ≈ 0#
  sum-zero⇒ (suc k) f nn z Fin.zero = nn-+-zero (nn Fin.zero) (nn-sum k _ (λ i → nn (Fin.suc i))) z
  sum-zero⇒ (suc k) f nn z (Fin.suc i) = sum-zero⇒ k (λ j → f (Fin.suc j)) (λ j → nn (Fin.suc j)) tail i
    where
    head : f Fin.zero ≈ 0#
    head = nn-+-zero (nn Fin.zero) (nn-sum k _ (λ j → nn (Fin.suc j))) z
    tail : sum (λ j → f (Fin.suc j)) ≈ 0#
    tail = trans (sym (+-identityˡ _)) (trans (+-congʳ (sym head)) z)

  box-zero⇒ : ∀ {m} d (F : Vec (Fin m) d → Carrier) → (∀ v → Nn (F v)) → box F ≈ 0# → ∀ v → F v ≈ 0#
  box-zero⇒ zero F nn z [] = z
  box-zero⇒ (suc d) F nn z (a ∷ v) =
    box-zero⇒ d (λ w → F (a ∷ w)) (λ w → nn (a ∷ w))
      (sum-zero⇒ _ _ (λ b → nn-box d _ (λ w → nn (b ∷ w))) z a) v

------------------------------------------------------------------------
-- Columns, row selections and the link to `Matrix.GramDeterminant`.

cols : Matrix n r → Vec (Row n) r
cols B = tabulate (λ j i → B i j)

-- The r × r submatrix of B on the rows p₁, …, p_r.
rowsOf : Matrix n r → Vec (Fin n) r → Matrix r r
rowsOf B p a b = B (lookup p a) b

private
  D-lookup : ∀ {m} (v : Vec (Row m) m) → D v ≈ det (lookup v)
  D-lookup v = reflexive (P.cong D (P.sym (tabulate∘lookup v)))

  cols-lookup : (B : Matrix n r) (j : Fin r) (i : Fin n) → lookup (cols B) j i P.≡ B i j
  cols-lookup B j i = P.cong (λ f → f i) (lookup∘tabulate (λ j i → B i j) j)

  gram-link : (B : Matrix n r) → gram-det B ≈ D (rows-times (cols B) (transposed (cols B)))
  gram-link {n} {r} B = trans (det-cong {r} entry) (sym (D-lookup {r} (rows-times (cols B) (transposed (cols B)))))
    where
    entry : ∀ j j′ → gram B j j′ ≈ lookup (rows-times (cols B) (transposed (cols B))) j j′
    entry j j′ = trans (sum-cong-≋ {n} (λ l → reflexive (P.cong₂ _*_ (P.sym (cols-lookup B j l)) (P.sym (cols-lookup B j′ l)))))
      (reflexive (P.sym (P.cong (λ r → r j′) (lookup-map j (λ r j′ → sum (λ l → r l * lookup (cols B) j′ l)) (cols B)))))

  minor-link : (B : Matrix n r) (S : Vec (Fin n) r) → D (map (restrict S) (cols B)) ≈ det (rowsOf B S)
  minor-link {n} {r} B S = trans (D-lookup {r} (map (restrict S) (cols B))) (trans (det-cong {r} entry) (det-transpose (rowsOf B S)))
    where
    entry : ∀ j a → lookup (map (restrict S) (cols B)) j a ≈ (rowsOf B S ᵀ) j a
    entry j a = reflexive (P.trans (P.cong (λ r → r a) (lookup-map j (restrict S) (cols B))) (cols-lookup B j (lookup S a)))

  rows-link : (B : Matrix n r) (p : Vec (Fin n) r) → D (map B p) ≈ det (rowsOf B p)
  rows-link {r = r} B p = trans (D-lookup {r} (map B p)) (det-cong {r} (λ a b → reflexive (P.cong (λ f → f b) (lookup-map a B p))))

-- A nonzero minor at any row selection gives a nonzero minor at an increasing one.
nonzero-sorted : (B : Matrix n r) (p : Vec (Fin n) r) → ¬ det (rowsOf B p) ≈ 0# →
  Increasing 0 (sort p) × ¬ det (rowsOf B (sort p)) ≈ 0#
nonzero-sorted {r = r} B p ne with sort-classify p
... | inj₁ inc = inc , λ z → ne (trans (sym (rows-link B p)) (trans alt (trans (*-congˡ (trans (rows-link B (sort p)) z)) (zeroʳ _))))
  where alt = sort-alternating (alt-map B (D-alternating r)) p
... | inj₂ adj = ⊥-elim (ne (trans (sym (rows-link B p)) (trans (sort-alternating (alt-map B (D-alternating r)) p)
    (trans (*-congʳ (ε-repeated p adj)) (zeroˡ _)))))

-- From x ≉ 0 and no zero divisors, x cancels.
cancel-nonzero : (∀ {x y} → x * y ≈ 0# → x ≈ 0# ⊎ y ≈ 0#) → ∀ {d} → ¬ d ≈ 0# → Cancel d
cancel-nonzero nzd {d} ne {x} {y} e with nzd {d} {x + - y} (trans (proj₁ distrib d x (- y)) (trans (+-cong refl (sym (-‿distribʳ-* d y)))
    (trans (+-cong e refl) (-‿inverseʳ (d * y)))))
  where open import Algebra.Properties.Ring ring using (-‿distribʳ-*)
... | inj₁ d0 = ⊥-elim (ne d0)
... | inj₂ xy = trans (sym (+-identityʳ x)) (trans (+-congˡ (sym (-‿inverseˡ y))) (trans (sym (+-assoc x (- y) y)) (trans (+-congʳ xy) (+-identityˡ y))))

------------------------------------------------------------------------
-- det(BᵀB) as a sum of squared minors over an ordered ring.

module Positivity {p} (O : SquareOrder p) where
  open SquareOrder O
  open WithOrder O

  private
    weight-cases : ∀ {d} (S : Vec (Fin n) d) → (Increasing 0 S × increasing-weight S ≈ 1#) ⊎ increasing-weight S ≈ 0#
    weight-cases S with increasing? 0 S
    ... | yes inc = inj₁ (inc , refl)
    ... | no _ = inj₂ refl

    weight-increasing : ∀ {d} (S : Vec (Fin n) d) → Increasing 0 S → increasing-weight S ≈ 1#
    weight-increasing S inc with increasing? 0 S
    ... | yes _ = refl
    ... | no ¬inc = ⊥-elim (¬inc inc)

    summand : Matrix n r → Vec (Fin n) r → Carrier
    summand B S = increasing-weight S * (D (map (restrict S) (cols B)) * D (map (restrict S) (cols B)))

    nn-term : (B : Matrix n r) (S : Vec (Fin n) r) → Nn (summand B S)
    nn-term B S with weight-cases S
    ... | inj₁ (_ , w1) = Nn-cong (sym (trans (*-congʳ w1) (*-identityˡ _))) (nn-square _)
    ... | inj₂ w0 = Nn-cong (sym (trans (*-congʳ w0) (zeroˡ _))) nn-0

    expansion : (B : Matrix n r) → gram-det B ≈ box {d = r} (summand B)
    expansion {r = r} B = trans (gram-link B) (gram-minors (cols B))

  -- det(BᵀB) = Σ_S det(B[S,·])², over increasing S.
  gram-det-nonneg : (B : Matrix n r) → Nn (gram-det B)
  gram-det-nonneg {r = r} B = Nn-cong (sym (expansion B)) (nn-box r (summand B) (nn-term B))

  -- A nonzero r × r minor at any row selection makes det(BᵀB) nonzero.
  gram-det-nonzero : (B : Matrix n r) (p : Vec (Fin n) r) → ¬ det (rowsOf B p) ≈ 0# → ¬ gram-det B ≈ 0#
  gram-det-nonzero {r = r} B p ne z with nonzero-sorted B p ne
  ... | inc , nes with weight-increasing (sort p) inc
  ...   | w1 = nes (trans (sym (minor-link B (sort p))) (sq0 (trans (sym (trans (*-congʳ w1) (*-identityˡ _)))
            (box-zero⇒ r (summand B) (nn-term B) (trans (sym (expansion B)) z) (sort p)))))
    where
    sq0 : ∀ {x} → x * x ≈ 0# → x ≈ 0#
    sq0 e with no-zero-divisors e
    ... | inj₁ x0 = x0
    ... | inj₂ x0 = x0

  -- If every r × r minor vanishes, det(BᵀB) = 0.
  gram-det-zero : (B : Matrix n r) → (∀ p → det (rowsOf B p) ≈ 0#) → gram-det B ≈ 0#
  gram-det-zero {r = r} B all0 = trans (expansion B) (trans (box-cong {d = r} summand0) (box-const-zero {d = r}))
    where
    summand0 : ∀ S → summand B S ≈ 0#
    summand0 S = trans (*-congˡ (*-cong m0 m0)) (trans (*-congˡ (zeroˡ _)) (zeroʳ _))
      where m0 = trans (minor-link B S) (all0 S)

  -- Full column rank (a nonzero r × r minor) makes det(BᵀB) cancellable, as `Matrix.GramProjector` needs.
  gram-det-cancel : (B : Matrix n r) (p : Vec (Fin n) r) → ¬ det (rowsOf B p) ≈ 0# → Cancel (gram-det B)
  gram-det-cancel B p ne = cancel-nonzero no-zero-divisors (gram-det-nonzero B p ne)
