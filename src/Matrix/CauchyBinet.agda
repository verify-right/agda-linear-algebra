{-# OPTIONS --safe --without-K #-}
-- The Cauchy–Binet formula.
--
-- For A (d × k) and B (k × d) over a commutative ring,
--   det(AB) = Σ_S det(B_S)·det(A^S)                       (`cauchy-binet`),
-- summed over the increasing words S = (s₁ < … < s_d) in Fin k (the
-- d-element subsets), where B_S has the rows s₁, …, s_d of B and A^S the
-- columns s₁, …, s_d of A. The sum runs over all words with weight
-- [S increasing] (`increasing-weight`).
-- Proof: both sides are multilinear in the rows of A, so by `product-expansion`
-- and `Matrix.Determinant.Multilinear.expansion` it is enough to compare them
-- for unit rows e_v. There the left side is det(B_v) = ε(v)·det(B_{sort v}); on
-- the right only S = sort v contributes, because for increasing S and w the
-- d × d matrix (δ(wᵢ, s_j)) has determinant δ(w, S) (`unit-minor`).
-- References: F. R. Gantmacher, The Theory of Matrices, Vol. 1, Chelsea,
--   1959, Chapter I, §2 (Binet–Cauchy formula). Mathlib
--   35ec9f9683d3b0b7779e3c3cad1eee404e19498b has no Cauchy–Binet theorem;
--   its `Matrix.det_mul` (Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean)
--   is the case k = d, here `Matrix.Determinant.det-mul`.
-- Provenance: lsernau/grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
--   grh/src/Lib/General/LinearAlgebra/MinorProducts.lean,
--   `New.det_mul_eq_sum_minors` (direct port; the Lean proof also
--   evaluates an alternating multilinear map on basis vectors; subsets are
--   increasing words here).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.CauchyBinet {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
import Level
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup; allFin)
open import Data.Vec.Properties using (≡-dec; map-lookup-allFin; map-∘)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; does; ¬_)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Alternating R using (alt-map)
import Algebra.Alternating
open import Matrix.Base semiring using (I; delta-left; delta-right)
open import Matrix.Determinant.Sign R
open import Matrix.Determinant R
open import Matrix.Determinant.Multilinear R using (ml-cong; ml-scale; ml-box; term-multilinear)
open import Matrix.Determinant.Multilinear R public using (Multilinear; expansion; D-multilinear)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_)

private
  variable k m : ℕ

------------------------------------------------------------------------
-- Unit rows

I-diag : ∀ {n} (a : Fin n) → I a a ≈ 1#
I-diag Fin.zero = refl
I-diag (Fin.suc a) = I-diag a

I-off : ∀ {n} {a b : Fin n} → ¬ a P.≡ b → I a b ≈ 0#
I-off {a = Fin.zero} {Fin.zero} ne = ⊥-elim (ne P.refl)
I-off {a = Fin.zero} {Fin.suc b} ne = refl
I-off {a = Fin.suc a} {Fin.zero} ne = refl
I-off {a = Fin.suc a} {Fin.suc b} ne = I-off (λ eq → ne (P.cong Fin.suc eq))

term-units-same : ∀ {d} (w : Vec (Fin m) d) → term (map I w) w ≈ 1#
term-units-same [] = refl
term-units-same (a ∷ w) = trans (*-cong (I-diag a) (term-units-same w)) (*-identityˡ 1#)

term-units-diff : ∀ {d} (w τ : Vec (Fin m) d) → ¬ w P.≡ τ → term (map I w) τ ≈ 0#
term-units-diff [] [] ne = ⊥-elim (ne P.refl)
term-units-diff (a ∷ w) (b ∷ τ) ne with a ≟ b
... | no a≢b = trans (*-congʳ (I-off a≢b)) (zeroˡ _)
... | yes P.refl = trans (*-congˡ (term-units-diff w τ (λ eq → ne (P.cong (a ∷_) eq)))) (zeroʳ _)

-- Σ_τ term(e_v, τ)·f(τ) = f(v).
pick : ∀ {d} (v : Vec (Fin m) d) (f : Vec (Fin m) d → Carrier) → box (λ τ → term (map I v) τ * f τ) ≈ f v
pick {d = d} v f = trans (box-cong {d = d} (λ τ → *-comm _ _)) (weighted-units f v)

------------------------------------------------------------------------
-- Minors

-- The columns s₁, …, s_d of a row.
restrict : ∀ {d} → Vec (Fin k) d → Row k → Row d
restrict S r j = r (lookup S j)

increasing-weight : ∀ {d} → Vec (Fin k) d → Carrier
increasing-weight S = if does (increasing? 0 S) then 1# else 0#
  where open import Data.Bool.Base using (if_then_else_)

private
  term-restrict : ∀ {d e} (S : Vec (Fin k) e) (rs : Vec (Row k) d) σ → term (map (restrict S) rs) σ P.≡ term rs (map (lookup S) σ)
  term-restrict S [] [] = P.refl
  term-restrict S (r ∷ rs) (a ∷ σ) = P.cong (r (lookup S a) *_) (term-restrict S rs σ)

  minor-multilinear : ∀ {d} (S : Vec (Fin k) d) → Multilinear (λ rs → D (map (restrict S) rs))
  minor-multilinear {d = d} S = ml-cong (λ rs → box-cong {d = d} (λ σ → *-congˡ (reflexive (P.sym (term-restrict S rs σ)))))
    (ml-box (λ σ rs → ε σ * term rs (map (lookup S) σ)) (λ σ → ml-scale (ε σ) (term-multilinear (map (lookup S) σ))))

  -- For increasing S and w, det(δ(wᵢ, s_j)) = δ(w, S).
  unit-minor : ∀ {d} (S : Vec (Fin k) d) (w : Vec (Fin k) d) → Increasing 0 S → Increasing 0 w →
    D (map (restrict S) (map I w)) ≈ term (map I w) S
  unit-minor {d = d} S w incS incw = begin
    box (λ σ → ε σ * term (map (restrict S) (map I w)) σ)
      ≈⟨ box-cong {d = d} (λ σ → trans (*-congˡ (reflexive (term-restrict S (map I w) σ))) (point σ)) ⟩
    box (λ σ → term (map I (allFin d)) σ * (ε σ * term (map I w) S))
      ≈⟨ pick (allFin d) (λ σ → ε σ * term (map I w) S) ⟩
    ε (allFin d) * term (map I w) S
      ≈⟨ trans (*-congʳ (ε-identity d)) (*-identityˡ _) ⟩
    term (map I w) S ∎
    where
    point : ∀ σ → ε σ * term (map I w) (map (lookup S) σ) ≈ term (map I (allFin d)) σ * (ε σ * term (map I w) S)
    point σ with ≡-dec _≟_ w (map (lookup S) σ)
    ... | yes eq = trans (*-congˡ (trans (reflexive (P.cong (λ t → term (map I w) t) (P.sym eq))) (term-units-same w)))
          (sym (trans (*-cong (trans (reflexive (P.cong (λ t → term (map I t) σ) (P.sym σ≡id))) (term-units-same σ))
                              (*-congˡ (trans (reflexive (P.cong (term (map I w)) (P.sym w≡S))) (term-units-same w))))
                       (*-identityˡ _)))
      where
      σ≡id : σ P.≡ allFin d
      σ≡id = increasing-identity σ (pullback-increasing S incS σ (P.subst (Increasing 0) eq incw))
      w≡S : w P.≡ S
      w≡S = P.trans eq (P.trans (P.cong (map (lookup S)) σ≡id) (map-lookup-allFin S))
    ... | no ne with ≡-dec _≟_ σ (allFin d)
    ...   | yes σ≡id = trans (*-congˡ (term-units-diff w _ ne)) (trans (zeroʳ _) (sym (trans (*-congˡ (trans (*-congˡ
              (term-units-diff w S (λ w≡S → ne (P.trans w≡S (P.sym (P.trans (P.cong (map (lookup S)) σ≡id) (map-lookup-allFin S)))))))
              (zeroʳ _))) (zeroʳ _))))
    ...   | no σ≢id = trans (*-congˡ (term-units-diff w _ ne)) (trans (zeroʳ _) (sym (trans (*-congʳ
              (term-units-diff (allFin d) σ (λ eq → σ≢id (P.sym eq)))) (zeroˡ _))))

-- For increasing S and w, det(δ(wᵢ, s_j)) = δ(w, S).
unit-minor-increasing : ∀ {d} (S w : Vec (Fin k) d) → Increasing 0 S → Increasing 0 w →
  D (map (restrict S) (map I w)) ≈ term (map I w) S
unit-minor-increasing = unit-minor

------------------------------------------------------------------------
-- Cauchy–Binet

cauchy-binet : ∀ {d} (rs : Vec (Row k) d) (B : Fin k → Row d) →
  D (rows-times rs B) ≈ box {m = k} {d = d} (λ S → increasing-weight S * (D (map B S) * D (map (restrict S) rs)))
cauchy-binet {k = k} {d = d} rs B = begin
  D (rows-times rs B)
    ≈⟨ product-expansion rs B ⟩
  box {m = k} {d = d} (λ σ → term rs σ * D (map B σ))
    ≈⟨ box-cong {d = d} (λ σ → *-congˡ (units σ)) ⟩
  box {m = k} {d = d} (λ σ → term rs σ * Φ (map I σ))
    ≈⟨ expansion right-multilinear rs ⟨
  Φ rs ∎
  where
  Φ : Vec (Row k) d → Carrier
  Φ rs = box {m = k} {d = d} (λ S → increasing-weight S * (D (map B S) * D (map (restrict S) rs)))

  right-multilinear : Multilinear Φ
  right-multilinear = ml-box {m = k} (λ S rs → increasing-weight S * (D (map B S) * D (map (restrict S) rs)))
    (λ S → ml-cong (λ rs → *-assoc _ _ _) (ml-scale (increasing-weight S * D (map B S)) (minor-multilinear S)))

  Ψ : Vec (Fin k) d → Vec (Fin k) d → Carrier
  Ψ S v = D (map (restrict S) (map I v))

  Ψ-sort : ∀ S v → Ψ S v ≈ ε v * Ψ S (sort v)
  Ψ-sort S v = sort-alternating
    (Algebra.Alternating.alt-cong R {G = λ v → D (map (λ a → restrict S (I a)) v)} {H = Ψ S} (λ v → reflexive (P.cong D (map-∘ (restrict S) I v)))
      (alt-map (λ a → restrict S (I a)) (D-alternating d))) v

  left : ∀ v → D (map B v) ≈ ε v * D (map B (sort v))
  left = sort-alternating (alt-map B (D-alternating d))

  units : ∀ v → D (map B v) ≈ Φ (map I v)
  units v with sort-classify v
  ... | inj₂ adj = trans (left v) (trans (*-congʳ (ε-repeated v adj)) (trans (zeroˡ _) (sym (trans
          (box-cong {d = d} (λ S → trans (*-congˡ (*-congˡ (trans (Ψ-sort S v) (trans (*-congʳ (ε-repeated v adj)) (zeroˡ _)))))
                                   (trans (*-congˡ (zeroʳ _)) (zeroʳ _))))
          (box-const-zero {m = k} {d = d})))))
  ... | inj₁ incw = sym (begin
    box {m = k} {d = d} (λ S → increasing-weight S * (D (map B S) * Ψ S v))
      ≈⟨ box-cong {d = d} point ⟩
    box {m = k} {d = d} (λ S → term (map I w) S * (increasing-weight S * (D (map B S) * ε v)))
      ≈⟨ pick w (λ S → increasing-weight S * (D (map B S) * ε v)) ⟩
    increasing-weight w * (D (map B w) * ε v)
      ≈⟨ trans (*-congʳ (weight-one w incw)) (trans (*-identityˡ _) (*-comm _ _)) ⟩
    ε v * D (map B w)
      ≈⟨ left v ⟨
    D (map B v) ∎)
    where
    w = sort v
    point : ∀ S → increasing-weight S * (D (map B S) * Ψ S v) ≈ term (map I w) S * (increasing-weight S * (D (map B S) * ε v))
    point S with increasing? 0 S
    ... | yes incS = trans (*-congˡ (*-congˡ (trans (Ψ-sort S v) (*-congˡ (unit-minor S w incS incw)))))
          (solve 4 (λ i b e t → i :* (b :* (e :* t)) := t :* (i :* (b :* e))) refl 1# (D (map B S)) (ε v) (term (map I w) S))
    ... | no _ = trans (zeroˡ _) (sym (trans (*-congˡ (zeroˡ _)) (zeroʳ _)))
    weight-one : ∀ w → Increasing 0 w → increasing-weight w ≈ 1#
    weight-one w inc with increasing? 0 w
    ... | yes _ = refl
    ... | no ¬inc = ⊥-elim (¬inc inc)
