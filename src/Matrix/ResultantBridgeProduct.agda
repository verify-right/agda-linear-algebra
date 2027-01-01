{-# OPTIONS --safe --without-K #-}
-- Res(f₁f₂, h) = Res(f₁, h)·Res(f₂, h) for monic f₁, f₂.
--
-- Over any commutative ring, with deg f₁ = a, deg f₂ = b:
--   * `res-mul-left`: det h(C) = det h(C₁) · det h(C₂) for the companion
--     matrices C of f₁f₂ and C₁, C₂ of the factors.
-- Proof: in the basis 1, X, …, X^(a−1), f₁, f₁X, …, f₁X^(b−1) of
-- R[X]/(f₁f₂), multiplication by h is block triangular with diagonal blocks
-- h(C₁) and h(C₂), and the change of basis is unitriangular.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002,
--   Chapter IV, §8, and Chapter XIII, §1.
-- Related formalization: formal-papers `Polynomial.Monic.resultant_mul_left`
--   (PaperLib/NumberTheory/FunctionField/PowerResidue.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; _≤_; z≤n; s≤s)
module Matrix.ResultantBridgeProduct {R : Set}
  {_⊕_ _⊗_ : R → R → R} {⊖_ : R → R} {𝟘 𝟙 : R}
  (isRing : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (m k : ℕ) (g₁ g₂ : ℕ → R)
  where

open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Polynomial.Base isRing
open import Polynomial.ListRing (record { isCommutativeRing = isRing }) using (X-shift)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Fin.Base as F using (Fin; toℕ; _↑ˡ_; _↑ʳ_; splitAt)
open import Data.Fin.Properties using (toℕ<n; toℕ-↑ˡ; toℕ-↑ʳ; splitAt-↑ˡ; splitAt-↑ʳ; splitAt⁻¹-↑ˡ; splitAt⁻¹-↑ʳ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
import Data.Nat.Properties as ℕP
open import Relation.Binary.PropositionalEquality as P using (refl; sym; trans; cong; cong₂; subst)
import Matrix.Resultant as Resultant
import Matrix.ResultantBridge as Bridge
import Matrix.Companion as Companion
import Matrix.Evaluation as Evaluation
open import Matrix.Determinant Ring using (det; det-mul; det-cong)
open import Matrix.Determinant.Triangular Ring using (unitriangular)
open import Matrix.Determinant.BlockTriangular Ring using (det-lt)
open import Algebra.FinSumBlocks (CommutativeRing.+-monoid Ring) using () renaming (sum-+ to sum-split)
open import Matrix.BlockCat (CommutativeRing.semiring Ring) using (vcat; hcat; fin-cases; vcat-↑ˡ; vcat-↑ʳ; hcat-↑ˡ; hcat-↑ʳ)
open import Matrix.Base (CommutativeRing.semiring Ring) using (Matrix; _≋_; I; sum; sum-cong-≋; sum-zero) renaming (_·_ to _∙_)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Ring) using (∑-distrib-+; *-distribˡ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Ring) using () renaming (sum to Σ)
open import Ring.IntegerSolver Ring using (solve; _:=_; _:+_; _:*_)
import Polynomial.IntegerSolver polyRing as S
private
  module K = CommutativeRing Ring
  module Q = CommutativeRing polyRing

f₁ f₂ : Poly
f₁ = Resultant.monic isRing m g₁
f₂ = Resultant.monic isRing k g₂

a b N : ℕ
a = suc m
b = suc k
N = a ℕ.+ b

-- The lower coefficients of f₁f₂.
g : ℕ → R
g i = coeff (f₁ *ₚ f₂) i

module B₁ = Bridge isRing m g₁
module B₂ = Bridge isRing k g₂
module B = Bridge isRing (m ℕ.+ b) g
open B using (Xpow)

private
  F : Poly
  F = Resultant.monic isRing (m ℕ.+ b) g

  module E₁ = Evaluation isRing (Companion.C Ring m g₁)
  module E₂ = Evaluation isRing (Companion.C Ring k g₂)
  module E = Evaluation isRing (Companion.C Ring (m ℕ.+ b) g)

  Xpow₁ : ∀ i → B₁.Xpow i ≡ Xpow i
  Xpow₁ zero = refl
  Xpow₁ (suc i) = cong (0# ∷_) (Xpow₁ i)
  Xpow₂ : ∀ i → B₂.Xpow i ≡ Xpow i
  Xpow₂ zero = refl
  Xpow₂ (suc i) = cong (0# ∷_) (Xpow₂ i)

  ------------------------------------------------------------------------
  -- f₁·q is monic of degree a + deg q.

  record Monic (p : Poly) (d : ℕ) : Set where
    constructor monic-of
    field
      top : coeff p d ≡ 1#
      above : ∀ i → d < i → coeff p i ≡ 0#
  open Monic

  tail-monic : ∀ d j {q e} → Monic q e → Monic (Resultant.tail-poly isRing m g₁ d j *ₚ q) (d ℕ.+ e)
  tail-monic zero j {q} {e} M = monic-of (trans (at one e) (top M)) (λ i lt → trans (at one i) (above M i lt))
    where
    one : const 1# *ₚ q ≈ₚ q
    one = Q.*-identityˡ q
  tail-monic (suc d) j {q} {e} M = monic-of
    (trans (step (d ℕ.+ e)) (trans (cong₂ _+_ (trans (cong (g₁ j *_) (above M _ (s≤s (ℕP.m≤n+m e d)))) (K.zeroʳ _))
      (top IH)) (K.+-identityˡ 1#)))
    high
    where
    IH = tail-monic d (suc j) M
    T = Resultant.tail-poly isRing m g₁ d (suc j)
    step : ∀ i → coeff ((g₁ j ∷ T) *ₚ q) (suc i) ≡ g₁ j * coeff q (suc i) + coeff (T *ₚ q) i
    step i = trans (coeff-+ (g₁ j · q) (0# ∷ T *ₚ q) (suc i)) (cong (_+ coeff (T *ₚ q) i) (coeff-· (g₁ j) q (suc i)))
    high : ∀ i → suc d ℕ.+ e < i → coeff ((g₁ j ∷ T) *ₚ q) i ≡ 0#
    high (suc i) (s≤s lt) = trans (step i) (trans (cong₂ _+_
      (trans (cong (g₁ j *_) (above M _ (ℕP.≤-trans (s≤s (ℕP.m≤n+m e d)) (ℕP.≤-trans lt (ℕP.n≤1+n i))))) (K.zeroʳ _))
      (above IH i lt)) (K.+-identityˡ 0#))

  f₂-monic : Monic f₂ b
  f₂-monic = monic-of (B₂.coeff-tail-top b 0) (λ i lt → B₂.coeff-tail-above b 0 i lt)

  Xpow-monic : ∀ d → Monic (Xpow d) d
  Xpow-monic zero = monic-of refl λ { (suc i) _ → refl }
  Xpow-monic (suc d) = monic-of (top (Xpow-monic d)) λ { (suc i) (s≤s lt) → above (Xpow-monic d) i lt }

  F≈ : F ≈ₚ f₁ *ₚ f₂
  F≈ = coeffs λ i → compare i (ℕP.<-cmp i N)
    where
    open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
    P = tail-monic a 0 f₂-monic
    compare : ∀ i → Tri (i < N) (i ≡ N) (N < i) → coeff F i ≡ coeff (f₁ *ₚ f₂) i
    compare i (tri< lt _ _) = B.coeff-tail-below N 0 i lt
    compare i (tri≈ _ refl _) = trans (B.coeff-tail-top N 0) (sym (top P))
    compare i (tri> _ _ gt) = trans (B.coeff-tail-above N 0 i gt) (sym (above P i gt))

  ------------------------------------------------------------------------
  -- Coefficients of f·r for short r.

  linear : ∀ d f r → length r ≤ d → ∀ n →
    coeff (f *ₚ r) n ≡ sum {d} (λ j → coeff r (toℕ j) * coeff (f *ₚ Xpow (toℕ j)) n)
  linear d f [] _ n = trans (at (Q.zeroʳ f) n)
    (sym (trans (sum-cong-≋ {d} (λ j → K.zeroˡ _)) (sum-zero d)))
  linear (suc d) f (c ∷ r) (s≤s le) n = trans (at decompose n)
    (trans (coeff-+ (c · (f *ₚ Xpow 0)) (0# ∷ f *ₚ r) n)
    (cong₂ _+_ (coeff-· c (f *ₚ Xpow 0) n) (shifted n)))
    where
    decompose : f *ₚ (c ∷ r) ≈ₚ c · (f *ₚ Xpow 0) +ₚ (0# ∷ f *ₚ r)
    decompose = Q.trans (Q.*-congˡ {f} (cons-decompose′ c r))
      (Q.trans (Q.distribˡ f (const c) (0# ∷ r))
      (Q.+-cong (Q.trans (*-const f c) (·-cong refl (≈-sym (Q.*-identityʳ f))))
                (Q.trans (Q.*-comm f (0# ∷ r)) (Q.trans (shift* r f) (cons-cong refl (Q.*-comm r f))))))
      where
      cons-decompose′ : ∀ c r → (c ∷ r) ≈ₚ const c +ₚ (0# ∷ r)
      cons-decompose′ c r = cons-cong (sym (K.+-identityʳ c)) ≈-refl
      shift* : ∀ p q → (0# ∷ p) *ₚ q ≈ₚ 0# ∷ p *ₚ q
      shift* p q = Q.trans (Q.*-congʳ {q} (≈-sym (X-shift p)))
        (Q.trans (Q.*-assoc X p q) (X-shift (p *ₚ q)))
    up : ∀ j → f *ₚ Xpow (suc j) ≈ₚ 0# ∷ f *ₚ Xpow j
    up j = Q.trans (Q.*-congˡ {f} (≈-sym (X-shift (Xpow j))))
      (Q.trans (S.solve 3 (λ f x p → f S.:* (x S.:* p) S.:= x S.:* (f S.:* p)) ≈-refl f X (Xpow j)) (X-shift (f *ₚ Xpow j)))
    shifted : ∀ n → coeff (0# ∷ f *ₚ r) n ≡ sum {d} (λ j → coeff r (toℕ j) * coeff (f *ₚ Xpow (suc (toℕ j))) n)
    shifted zero = sym (trans (sum-cong-≋ {d} (λ j → trans (cong (coeff r (toℕ j) *_) (at (up (toℕ j)) 0)) (K.zeroʳ _))) (sum-zero d))
    shifted (suc n) = trans (linear d f r le n)
      (sum-cong-≋ {d} (λ j → cong (coeff r (toℕ j) *_) (sym (at (up (toℕ j)) (suc n)))))

  ------------------------------------------------------------------------
  -- The adapted basis and the change of basis.

  basis : Fin N → Poly
  basis l = [ (λ i → Xpow (toℕ i)) , (λ j → f₁ *ₚ Xpow (toℕ j)) ]′ (splitAt a l)

  basis-monic : ∀ l → Monic (basis l) (toℕ l)
  basis-monic l with splitAt a l in eq
  ... | inj₁ i = subst (Monic (Xpow (toℕ i))) (trans (sym (toℕ-↑ˡ i b)) (cong toℕ (splitAt⁻¹-↑ˡ eq))) (Xpow-monic (toℕ i))
  ... | inj₂ j = subst (Monic (f₁ *ₚ Xpow (toℕ j))) (trans (sym (toℕ-↑ʳ a j)) (cong toℕ (splitAt⁻¹-↑ʳ eq)))
    (tail-monic a 0 (Xpow-monic (toℕ j)))

  P : Matrix N N
  P i l = coeff (basis l) (toℕ i)

  det-P : det P ≡ 1#
  det-P = unitriangular P (λ i l lt → above (basis-monic l) (toℕ i) lt) (λ i → top (basis-monic i))

  coord-basis : ∀ l i → B.coord (basis l) i ≡ P i l
  coord-basis l i = B.coord-below (basis l)
    (λ d le → above (basis-monic l) d (ℕP.<-≤-trans (toℕ<n l) le)) i

  ------------------------------------------------------------------------
  -- One column of h·basis: h·b = r + f₁·s modulo f₁f₂.

  element : Fin a ⊎ Fin b → Poly
  element = [ (λ i → Xpow (toℕ i)) , (λ j → f₁ *ₚ Xpow (toℕ j)) ]′

  record Column (h : Poly) (x : Fin a ⊎ Fin b) : Set where
    constructor column-of
    field
      r s w : Poly
      r-short : length r ≤ a
      s-short : length s ≤ b
      equation : h *ₚ element x ≈ₚ (r +ₚ f₁ *ₚ s) +ₚ F *ₚ w
      upper : ∀ t → coeff r (toℕ t) ≡ [ (λ i → E₁.ev h t i) , (λ _ → 0#) ]′ x
      lower : ∀ t → coeff s (toℕ t) ≡ [ (λ _ → coeff s (toℕ t)) , (λ j → E₂.ev h t j) ]′ x

  regroup : ∀ {p r s q w} → p ≈ₚ r +ₚ f₁ *ₚ q → q ≈ₚ s +ₚ f₂ *ₚ w → p ≈ₚ (r +ₚ f₁ *ₚ s) +ₚ F *ₚ w
  regroup {p} {r} {s} {q} {w} e e′ = Q.trans e (Q.trans (Q.+-cong (≈-refl {r}) (Q.*-congˡ {f₁} e′))
    (Q.trans (S.solve 5 (λ r f s g w → r S.:+ f S.:* (s S.:+ g S.:* w) S.:= (r S.:+ f S.:* s) S.:+ (f S.:* g) S.:* w)
      ≈-refl r f₁ s f₂ w)
    (Q.+-cong (≈-refl {r +ₚ f₁ *ₚ s}) (Q.*-congʳ {w} (≈-sym F≈)))))

  column : ∀ h x → Column h x
  column h (inj₁ i) = from₁ (B₁.reduction (h *ₚ Xpow (toℕ i)))
    where
    from₁ : B₁.Reduction (h *ₚ Xpow (toℕ i)) → Column h (inj₁ i)
    from₁ (B₁.reduced r q short e) = from₂ (B₂.reduction q)
      where
      from₂ : B₂.Reduction q → Column h (inj₁ i)
      from₂ (B₂.reduced s w short′ e′) = column-of r s w short short′ (regroup {h *ₚ Xpow (toℕ i)} {r} {s} {q} {w} e e′)
        (λ t → sym (trans (E₁-column t) (trans (B₁.coord-mod {h *ₚ Xpow (toℕ i)} {r} {q} e t) (B₁.coord-short r short t))))
        (λ _ → refl)
        where
        E₁-column : ∀ t → E₁.ev h t i ≡ B₁.coord (h *ₚ Xpow (toℕ i)) t
        E₁-column t = trans (B₁.column h t i) (cong (λ x → B₁.coord (h *ₚ x) t) (Xpow₁ (toℕ i)))
  column h (inj₂ j) = from (B₂.reduction (h *ₚ Xpow (toℕ j)))
    where
    from : B₂.Reduction (h *ₚ Xpow (toℕ j)) → Column h (inj₂ j)
    from (B₂.reduced s w short e) = column-of [] s w z≤n short
      (Q.trans (S.solve 3 (λ h f x → h S.:* (f S.:* x) S.:= f S.:* (h S.:* x)) ≈-refl h f₁ (Xpow (toℕ j)))
      (Q.trans (Q.*-congˡ {f₁} e) (Q.trans (Q.distribˡ f₁ s (f₂ *ₚ w))
        (Q.+-cong (≈-sym (Q.+-identityˡ (f₁ *ₚ s)))
          (Q.trans (≈-sym (Q.*-assoc f₁ f₂ w)) (Q.*-congʳ {w} (≈-sym F≈)))))))
      (λ _ → refl)
      (λ t → sym (trans (B₂.column h t j) (trans (cong (λ x → B₂.coord (h *ₚ x) t) (Xpow₂ (toℕ j)))
        (trans (B₂.coord-mod {h *ₚ Xpow (toℕ j)} {s} {w} e t) (B₂.coord-short s short t)))))

  ------------------------------------------------------------------------
  -- h·basis = basis·T.

  module _ (h : Poly) where
    open Column using (r; s)

    col : ∀ l → Column h (splitAt a l)
    col l = column h (splitAt a l)

    T : Matrix N N
    T t l = [ (λ i → coeff (r (col l)) (toℕ i)) , (λ j → coeff (s (col l)) (toℕ j)) ]′ (splitAt a t)

    private
      short-above : ∀ (p : Poly) d → length p ≤ d → ∀ i → d ≤ i → coeff p i ≡ 0#
      short-above [] d _ i _ = refl
      short-above (c ∷ p) (suc d) (s≤s le) (suc i) (s≤s le′) = short-above p d le i le′

    product : E.ev h ∙ P ≋ P ∙ T
    product i l = trans left (sym right)
      where
      open Column (col l) using (r-short; s-short; equation) renaming (r to r′; s to s′; w to w′)
      n = toℕ i

      vanishes : ∀ d → N ≤ d → coeff (r′ +ₚ f₁ *ₚ s′) d ≡ 0#
      vanishes d le = trans (coeff-+ r′ (f₁ *ₚ s′) d) (trans (cong₂ _+_
        (short-above r′ a r-short d (ℕP.≤-trans (ℕP.m≤m+n a b) le))
        (trans (linear b f₁ s′ s-short d) (trans (sum-cong-≋ {b} (λ j → trans (cong (coeff s′ (toℕ j) *_)
          (above (tail-monic a 0 (Xpow-monic (toℕ j))) d (ℕP.<-≤-trans (ℕP.+-monoʳ-< a (toℕ<n j)) le)))
          (K.zeroʳ _))) (sum-zero b))))
        (K.+-identityˡ 0#))

      left : (E.ev h ∙ P) i l ≡ coeff r′ n + coeff (f₁ *ₚ s′) n
      left = trans (sum-cong-≋ {N} (λ t → cong (E.ev h i t *_) (sym (coord-basis l t))))
        (trans (sym (B.coord-* h (basis l) i))
        (trans (B.coord-mod {h *ₚ basis l} {r′ +ₚ f₁ *ₚ s′} {w′} equation i)
        (trans (B.coord-below (r′ +ₚ f₁ *ₚ s′) vanishes i) (coeff-+ r′ (f₁ *ₚ s′) n))))

      right : (P ∙ T) i l ≡ coeff r′ n + coeff (f₁ *ₚ s′) n
      right = trans (sum-split a b (λ t → P i t * T t l)) (cong₂ _+_
        (trans (sum-cong-≋ {a} upper-term) (trans (sym (linear a (const 1#) r′ r-short n)) (at (Q.*-identityˡ r′) n)))
        (trans (sum-cong-≋ {b} lower-term) (sym (linear b f₁ s′ s-short n))))
        where
        upper-term : ∀ t → P i (t ↑ˡ b) * T (t ↑ˡ b) l ≡ coeff r′ (toℕ t) * coeff (const 1# *ₚ Xpow (toℕ t)) n
        upper-term t = trans (cong₂ _*_
          (trans (cong (λ x → coeff (element x) n) (splitAt-↑ˡ a t b)) (sym (at (Q.*-identityˡ (Xpow (toℕ t))) n)))
          (cong [ (λ i → coeff r′ (toℕ i)) , (λ j → coeff s′ (toℕ j)) ]′ (splitAt-↑ˡ a t b))) (K.*-comm _ _)
        lower-term : ∀ j → P i (a ↑ʳ j) * T (a ↑ʳ j) l ≡ coeff s′ (toℕ j) * coeff (f₁ *ₚ Xpow (toℕ j)) n
        lower-term j = trans (cong₂ _*_
          (cong (λ x → coeff (element x) n) (splitAt-↑ʳ a b j))
          (cong [ (λ i → coeff r′ (toℕ i)) , (λ j → coeff s′ (toℕ j)) ]′ (splitAt-↑ʳ a b j))) (K.*-comm _ _)

    S : Matrix b a
    S j i = coeff (s (column h (inj₁ i))) (toℕ j)

    triangle : Matrix N N
    triangle = vcat (hcat (E₁.ev h) (λ _ _ → 0#)) (hcat S (E₂.ev h))

    T-blocks : T ≋ triangle
    T-blocks t l = fin-cases a b (λ t → T t l ≡ triangle t l)
      (λ t → fin-cases a b (λ l → T (t ↑ˡ b) l ≡ triangle (t ↑ˡ b) l) (upper-left t) (upper-right t) l)
      (λ t → fin-cases a b (λ l → T (a ↑ʳ t) l ≡ triangle (a ↑ʳ t) l) (lower-left t) (lower-right t) l)
      t
      where
      -- The entry (t, l) in terms of the column of l.
      at-T : ∀ x y t l → splitAt a t ≡ x → splitAt a l ≡ y →
        T t l ≡ [ (λ i → coeff (r (column h y)) (toℕ i)) , (λ j → coeff (s (column h y)) (toℕ j)) ]′ x
      at-T _ _ _ _ refl refl = refl
      upper-row : ∀ t l → triangle (t ↑ˡ b) l ≡ hcat (E₁.ev h) (λ _ _ → 0#) t l
      upper-row t l = vcat-↑ˡ (hcat (E₁.ev h) (λ _ _ → 0#)) (hcat S (E₂.ev h)) t l
      lower-row : ∀ t l → triangle (a ↑ʳ t) l ≡ hcat S (E₂.ev h) t l
      lower-row t l = vcat-↑ʳ (hcat (E₁.ev h) (λ _ _ → 0#)) (hcat S (E₂.ev h)) t l
      upper-left : ∀ t i → T (t ↑ˡ b) (i ↑ˡ b) ≡ triangle (t ↑ˡ b) (i ↑ˡ b)
      upper-left t i = trans (at-T (inj₁ t) (inj₁ i) (t ↑ˡ b) (i ↑ˡ b) (splitAt-↑ˡ a t b) (splitAt-↑ˡ a i b))
        (trans (Column.upper (column h (inj₁ i)) t)
        (sym (trans (upper-row t (i ↑ˡ b)) (hcat-↑ˡ (E₁.ev h) (λ _ _ → 0#) t i))))
      upper-right : ∀ t j → T (t ↑ˡ b) (a ↑ʳ j) ≡ triangle (t ↑ˡ b) (a ↑ʳ j)
      upper-right t j = trans (at-T (inj₁ t) (inj₂ j) (t ↑ˡ b) (a ↑ʳ j) (splitAt-↑ˡ a t b) (splitAt-↑ʳ a b j))
        (trans (Column.upper (column h (inj₂ j)) t)
        (sym (trans (upper-row t (a ↑ʳ j)) (hcat-↑ʳ (E₁.ev h) (λ _ _ → 0#) t j))))
      lower-left : ∀ t i → T (a ↑ʳ t) (i ↑ˡ b) ≡ triangle (a ↑ʳ t) (i ↑ˡ b)
      lower-left t i = trans (at-T (inj₂ t) (inj₁ i) (a ↑ʳ t) (i ↑ˡ b) (splitAt-↑ʳ a b t) (splitAt-↑ˡ a i b))
        (sym (trans (lower-row t (i ↑ˡ b)) (hcat-↑ˡ S (E₂.ev h) t i)))
      lower-right : ∀ t j → T (a ↑ʳ t) (a ↑ʳ j) ≡ triangle (a ↑ʳ t) (a ↑ʳ j)
      lower-right t j = trans (at-T (inj₂ t) (inj₂ j) (a ↑ʳ t) (a ↑ʳ j) (splitAt-↑ʳ a b t) (splitAt-↑ʳ a b j))
        (trans (Column.lower (column h (inj₂ j)) t)
        (sym (trans (lower-row t (a ↑ʳ j)) (hcat-↑ʳ S (E₂.ev h) t j))))

  res-mul-left : ∀ h → Resultant.res isRing (m ℕ.+ b) g h ≡
    Resultant.res isRing m g₁ h * Resultant.res isRing k g₂ h
  res-mul-left h = trans (sym (K.*-identityʳ _)) (trans (cong (det (E.ev h) *_) (sym det-P))
    (trans (sym (det-mul (E.ev h) P))
    (trans (det-cong {M = E.ev h ∙ P} {N = P ∙ T h} (product h))
    (trans (det-mul P (T h)) (trans (cong (_* det (T h)) det-P) (trans (K.*-identityˡ _)
    (trans (det-cong {M = T h} {N = triangle h} (T-blocks h)) (det-lt (E₁.ev h) (S h) (E₂.ev h)))))))))

-- Public statements.
-- The monic polynomial with the coefficients g of f₁f₂ is f₁f₂.
monic-product : Resultant.monic isRing (m ℕ.+ b) g ≈ₚ f₁ *ₚ f₂
monic-product = F≈

-- Res(f₁f₂, h) = Res(f₁, h)·Res(f₂, h).
res-mul-first : ∀ h → Resultant.res isRing (m ℕ.+ b) g h ≡
  Resultant.res isRing m g₁ h * Resultant.res isRing k g₂ h
res-mul-first = res-mul-left
