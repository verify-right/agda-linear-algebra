{-# OPTIONS --safe --without-K #-}
-- A monic polynomial of degree d with d distinct roots is the product of the linear factors.
--
-- Let K be a field with decidable equality and π monic of degree d = length L, where L lists d
-- distinct roots of π. Then
--   `monic-roots`: π ≈ₚ Π_{a ∈ L} (X − a).
-- Proof: the factor theorem gives (X − a) ∣ π for each root a, and for distinct roots the product
-- F = Π (X − a) divides π (`Algebra.Polynomial.Roots.Domain.product-divides`). So π = c·F. Both
-- π and F are monic of degree d (`monic-linProd`), so c has degree 0 and leading coefficient 1,
-- that is c = 1.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Chapter IV, §1, Theorem 1.4 and Corollary 1.5.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong)
open import Relation.Binary.Definitions using (DecidableEquality)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)

module LinearAlgebra.MonicRootFactorization {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as ℕP
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
import Data.List.Relation.Unary.AllPairs as AP
import Data.List.Relation.Unary.AllPairs.Properties as AllPairsP
open import Data.Empty using (⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Base using (id)
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isField
open import Algebra.Polynomial.Degree isField _≟_ hiding (module Domain)
import Algebra.Polynomial.Degree isField _≟_ as Deg
import Algebra.Polynomial.Roots isField _≟_ as RT
import Algebra.Polynomial.MonogenicField isField _≟_ inverse as MF
open import Algebra.Polynomial.MonicCount isField _≟_ inverse using (MonicOf; monic-of-degree)
open import Algebra.Polynomial.MonicFactor isField _≟_ inverse nontrivial using (monic-*; monic-degree; top-*)
open import Matrix.ResultantRoot isField using (linProd)
import Matrix.Resultant as Resultant
open CommutativeRing Ring using () renaming (*-identityʳ to *ᴬ-identityʳ)

private
  module D = RT.Domain nontrivial MF.integral

  lin′ : A → Poly
  lin′ a = (⊖ a) ∷ 𝟙 ∷ []

-- X − a is monic of degree 1.
monic-lin : ∀ a → MonicOf (lin′ a) 1
monic-lin a = monic-of-degree refl λ { (suc (suc k)) _ → refl ; zero () ; (suc zero) (ℕ.s≤s ()) }

-- Π (X − a) is monic of degree length L.
monic-linProd : ∀ L → MonicOf (linProd L) (length L)
monic-linProd [] = monic-of-degree refl λ { (suc k) _ → refl ; zero () }
monic-linProd (a ∷ L) = monic-* (monic-lin a) (monic-linProd L)

-- Π (X − a) agrees with the product of `Roots.factors` for multiplicity one.
factors-linProd : ∀ L → D.factors (map (λ a → a , 1) L) ≈ₚ linProd L
factors-linProd [] = ≈-refl
factors-linProd (a ∷ L) = ≈-trans (*-cong (*-identityʳ (RT.lin a)) (factors-linProd L)) ≈-refl

private
  rs : List A → D.Roots
  rs = map (λ a → a , 1)

  distinct-rs : ∀ {L} → AllPairs _≢_ L → D.Distinct (rs L)
  distinct-rs d = AllPairsP.map⁺ (AP.map id d)

  -- The factor theorem for a root of π, in the form `pow (lin a) 1 ∣ π`.
  divide-rs : ∀ {π L} → All (λ a → eval π a ≡ 𝟘) L → D.Divide π (rs L)
  divide-rs {π} z = AllP.map⁺ (All.map one z)
    where
    one : ∀ {a} → eval π a ≡ 𝟘 → RT.pow (RT.lin a) 1 ∣ π
    one {a} r = divides (_∣_.quotient d) (≈-trans (_∣_.equation d) (*-congʳ (_∣_.quotient d) (≈-sym (*-identityʳ (RT.lin a)))))
      where d = RT.root-factor a π r

  -- π = c·F with π and F monic of the same degree forces c = 1.
  unit-quotient : ∀ {π F c d} → MonicOf π d → MonicOf F d → π ≈ₚ c *ₚ F → π ≈ₚ F
  unit-quotient {π} {F} {c} {d} M N e with view c
  ... | zero-poly z = ⊥-elim (degree-nonzero (monic-degree M) (≈-trans e (zero-* F z)))
  ... | degree k K _ = go k K (degree-unique (degree-cong (≈-sym e) (D.degree-* K (monic-degree N))) (monic-degree M))
    where
    go : ∀ k → Degree c k → k ℕ.+ d ≡ d → π ≈ₚ F
    go zero K _ = ≈-trans e (≈-trans (*-cong c≈1 (≈-refl {F})) (*-identityˡ F))
      where
      c1 : coeff c 0 ≡ 𝟙
      c1 = trans (sym (*ᴬ-identityʳ (coeff c 0))) (trans (cong (coeff c 0 *_) (sym (MonicOf.top N)))
        (trans (sym (top-* K (monic-degree N))) (trans (sym (at e d)) (MonicOf.top M))))
      c≈1 : c ≈ₚ const 𝟙
      c≈1 = coeffs λ { zero → c1 ; (suc n) → above K (suc n) (ℕ.s≤s ℕ.z≤n) }
    go (suc k) K eq = ⊥-elim (ℕP.m≢1+n+m d (sym eq))

monic-roots : ∀ π L → MonicOf π (length L) → AllPairs _≢_ L → All (λ a → eval π a ≡ 𝟘) L → π ≈ₚ linProd L
monic-roots π L M dist z with D.product-divides π (rs L) (distinct-rs dist) (divide-rs z)
... | divides c e = unit-quotient {π} {linProd L} {c} M (monic-linProd L) (≈-trans e (*-cong (≈-refl {c}) (factors-linProd L)))

------------------------------------------------------------------------
-- The monic polynomial with lower coefficients g of `Matrix.Resultant` is a monic P of degree m + 1.

private
  module _ (m₀ : ℕ) (g : ℕ → A) where

    -- coefficients of the list g j, g (j+1), …, 1 with k + 1 entries.
    tail-lt : ∀ m j i → i ℕ.< m → coeff (Resultant.tail-poly isField m₀ g m j) i ≡ g (j ℕ.+ i)
    tail-lt (suc m) j zero _ = cong g (sym (ℕP.+-identityʳ j))
    tail-lt (suc m) j (suc i) (ℕ.s≤s lt) = trans (tail-lt m (suc j) i lt) (cong g (sym (ℕP.+-suc j i)))

    tail-top : ∀ m j → coeff (Resultant.tail-poly isField m₀ g m j) m ≡ 𝟙
    tail-top zero j = refl
    tail-top (suc m) j = tail-top m (suc j)

    tail-above : ∀ m j i → m ℕ.< i → coeff (Resultant.tail-poly isField m₀ g m j) i ≡ 𝟘
    tail-above zero j (suc i) _ = refl
    tail-above (suc m) j (suc i) (ℕ.s≤s lt) = tail-above m (suc j) i lt

-- `Resultant.monic m (coeff P)` is P itself.
monic-tail : ∀ m P → MonicOf P (suc m) → Resultant.monic isField m (coeff P) ≈ₚ P
monic-tail m P M = coeffs λ i → go i (ℕP.<-cmp i (suc m))
  where
  open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
  go : ∀ i → Relation.Binary.Definitions.Tri (i ℕ.< suc m) (i ≡ suc m) (suc m ℕ.< i) →
    coeff (Resultant.monic isField m (coeff P)) i ≡ coeff P i
  go i (tri< lt _ _) = trans (tail-lt m (coeff P) (suc m) 0 i lt) (cong (coeff P) (ℕP.+-identityˡ i))
  go i (tri≈ _ refl _) = trans (tail-top m (coeff P) (suc m) 0) (sym (MonicOf.top M))
  go i (tri> _ _ gt) = trans (tail-above m (coeff P) (suc m) 0 i gt) (sym (MonicOf.above M i gt))
