{-# OPTIONS --safe --without-K #-}
-- O/(t^k·u) ≅ K^k for the local ring O = K[t]_(t) and a unit u of O.
--
-- `truncated-inverse`: every d ∈ K[t] with d(0) ≠ 0 has an inverse modulo t^k: d·e = 1 + t^k·q.
-- Proof by induction on k: if d·e = 1 + t^k·q, then q − c·q(0)·d has zero constant term for c = d(0)⁻¹,
-- so it is t·w, and e − t^k·c·q(0) is an inverse modulo t^{k+1}.
-- `local-quotient`: x = n/d ↦ the first k coefficients of n·e, with d·e ≡ 1 mod t^k, is a coordinate
-- system for O/(t^k) of length k. Reduction r x = n·e satisfies x ≡ r x mod t^k in O (`reduce-≡`), and two
-- polynomials are congruent mod t^k in O exactly when they are in K[t] (`embed-reflects`), so the K[t]
-- system `Algebra.Polynomial.QuotientCoordinates.monic-quotient` for t^k transfers to O.
-- `unit-quotient`: the same for t^k·u with u a unit of O.
-- Reference: M. F. Atiyah and I. G. Macdonald, Introduction to Commutative Algebra, Addison-Wesley,
--   1969, Ch. 3, Proposition 3.11 (ideals of a localization); here O/(t^k) ≅ K[t]/(t^k).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
open import Relation.Binary.Definitions using (DecidableEquality)
module Algebra.Polynomial.LocalQuotientCoordinates {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (_≟_ : DecidableEquality A)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (1≢0 : 𝟙 ≢ 𝟘)
  where

open import Algebra.Polynomial.Base isField hiding (_+_; _*_; -_)
open import Algebra.Polynomial.LocalAtZero isField _≟_ inverse 1≢0
open import Polynomial.ListRing Ring using (X-shift)
open import Polynomial.ListTaylor Ring using (pow)
open import Polynomial.MixedRadixBasis Ring using (Monic; Monic-Xpow; Monic-one; Monic-cong; Monic-deg)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.Core using (Rel)
import Relation.Binary.PropositionalEquality as P
import Algebra.CoordinateSystem
import Algebra.ModuloElement
import Algebra.Polynomial.QuotientCoordinates
import Ring.IntegerSolver

private
  module F = CommutativeRing Ring
  module PR = CommutativeRing polyRing
  module L = CommutativeRing localRing

open import Algebra.ModuloElement localRing public using () renaming (Mod to ModL)
private module ML = Algebra.ModuloElement localRing

------------------------------------------------------------------------
-- Inverse modulo t^k.

private
  open Ring.IntegerSolver polyRing using (solve; _:=_; _:+_; _:*_; :-_; con)
  open import Relation.Binary.Reasoning.Setoid PR.setoid

  x-factor : ∀ p → coeff p 0 ≡ 0# → Σ Poly λ w → p ≈ₚ X *ₚ w
  x-factor [] _ = [] , ≈-sym (PR.zeroʳ X)
  x-factor (a ∷ p) z = p , ≈-trans (cons-cong z (≈-refl {p})) (≈-sym (X-shift p))

truncated-inverse : ∀ k d → Regular d → Σ Poly λ e → Σ Poly λ q → d *ₚ e ≈ₚ const 1# +ₚ pow X k *ₚ q
truncated-inverse zero d rd = [] , -ₚ const 1# ,
  solve 1 (λ d → d :* con (+ 0) := con (+ 1) :+ con (+ 1) :* (:- con (+ 1))) PR.refl d
truncated-inverse (suc k) d rd = e +ₚ -ₚ (P′ *ₚ s) , w , (begin
  d *ₚ (e +ₚ -ₚ (P′ *ₚ s))               ≈⟨ solve 4 (λ d e P′ s → d :* (e :+ :- (P′ :* s)) := d :* e :+ P′ :* (:- (s :* d))) PR.refl d e P′ s ⟩
  d *ₚ e +ₚ P′ *ₚ (-ₚ (s *ₚ d))            ≈⟨ +-cong de (≈-refl {P′ *ₚ (-ₚ (s *ₚ d))}) ⟩
  (const 1# +ₚ P′ *ₚ q) +ₚ P′ *ₚ (-ₚ (s *ₚ d)) ≈⟨ solve 4 (λ P′ q s d → (con (+ 1) :+ P′ :* q) :+ P′ :* (:- (s :* d)) := con (+ 1) :+ P′ :* (q :+ :- (s :* d))) PR.refl P′ q s d ⟩
  const 1# +ₚ P′ *ₚ r                     ≈⟨ +-cong (≈-refl {const 1#}) (*-cong (≈-refl {P′}) rw) ⟩
  const 1# +ₚ P′ *ₚ (X *ₚ w)              ≈⟨ solve 3 (λ P′ X w → con (+ 1) :+ P′ :* (X :* w) := con (+ 1) :+ (X :* P′) :* w) PR.refl P′ X w ⟩
  const 1# +ₚ pow X (suc k) *ₚ w          ∎)
  where
  P′ = pow X k
  IH = truncated-inverse k d rd
  e = proj₁ IH
  q = proj₁ (proj₂ IH)
  de = proj₂ (proj₂ IH)
  c = proj₁ (inverse (coeff d 0) rd)
  q0 = coeff q 0
  s = const (c F.* q0)
  r = q +ₚ -ₚ (s *ₚ d)
  key : (c F.* q0) F.* coeff d 0 ≡ q0
  key = P.trans (P.trans (F.*-assoc c q0 (coeff d 0)) (P.trans (F.*-comm c (q0 F.* coeff d 0))
    (P.trans (F.*-assoc q0 (coeff d 0) c) (P.cong (q0 F.*_) (P.trans (F.*-comm (coeff d 0) c)
      (P.trans (F.*-comm c (coeff d 0)) (proj₂ (inverse (coeff d 0) rd))))))))
    (F.*-identityʳ q0)
  r0 : coeff r 0 ≡ 0#
  r0 = P.trans (coeff-+ q (-ₚ (s *ₚ d)) 0) (P.trans (P.cong (q0 F.+_) (P.trans (coeff-neg (s *ₚ d) 0)
    (P.cong F.-_ (P.trans (coeff0-* s d) key)))) (F.-‿inverseʳ q0))
  w = proj₁ (x-factor r r0)
  rw = proj₂ (x-factor r r0)

------------------------------------------------------------------------
-- The coordinate system.

private
  module QC = Algebra.Polynomial.QuotientCoordinates Ring (λ a → a ≟ 0#) inverse 1≢0

-- The K-action on O.
_∙_ : A → Loc → Loc
a ∙ x = embed (const a) *ᴸ x

module CSL = Algebra.CoordinateSystem Ring (λ a → a ≟ 0#) inverse 1≢0 {V = Loc} _≈ᴸ_ _+ᴸ_ 0ᴸ _∙_ (L.+-identityˡ 0ᴸ)

module _ (k : ℕ) where
  private
    T = embed (pow X k)

    monic : Monic k (pow X k)
    monic = Monic-cong {p = pow X k *ₚ const 1#} (PR.*-identityʳ (pow X k))
      (Monic-deg {p = pow X k *ₚ const 1#} (NP.+-identityʳ k) (Monic-Xpow k Monic-one))

    module C = QC.Sys (QC.monic-quotient (pow X k) monic)

  -- The reduction of n/d: n·e with d·e ≡ 1 mod t^k.
  reduce : Loc → Poly
  reduce x = num x *ₚ proj₁ (truncated-inverse k (den x) (regular x))

  reduce-≡ : ∀ x → ModL T x (embed (reduce x))
  reduce-≡ (frac n d rd) = frac (-ₚ (n *ₚ q)) d rd , (begin
    n *ₚ (const 1# *ₚ (const 1# *ₚ d))
      ≈⟨ solve 4 (λ n d P′ q → n :* (con (+ 1) :* (con (+ 1) :* d)) := (n :* d) :* ((con (+ 1) :+ P′ :* q) :+ :- (P′ :* q))) PR.refl n d (pow X k) q ⟩
    (n *ₚ d) *ₚ ((const 1# +ₚ pow X k *ₚ q) +ₚ -ₚ (pow X k *ₚ q))
      ≈⟨ *-cong (≈-refl {n *ₚ d}) (+-cong (≈-sym de) (≈-refl { -ₚ (pow X k *ₚ q)})) ⟩
    (n *ₚ d) *ₚ (d *ₚ e +ₚ -ₚ (pow X k *ₚ q))
      ≈⟨ solve 5 (λ n d e P′ q → (n :* d) :* (d :* e :+ :- (P′ :* q))
           := ((n :* e) :* (con (+ 1) :* d) :+ (P′ :* (:- (n :* q))) :* con (+ 1)) :* d) PR.refl n d e (pow X k) q ⟩
    ((n *ₚ e) *ₚ (const 1# *ₚ d) +ₚ (pow X k *ₚ (-ₚ (n *ₚ q))) *ₚ const 1#) *ₚ d ∎)
    where
    I = truncated-inverse k d rd
    e = proj₁ I
    q = proj₁ (proj₂ I)
    de = proj₂ (proj₂ I)

  embed-reflects : ∀ {p p′} → ModL T (embed p) (embed p′) → QC.Mod (pow X k) p p′
  embed-reflects {p} {p′} (frac m d rd , H) = m *ₚ e +ₚ -ₚ ((p +ₚ -ₚ p′) *ₚ q) , (begin
    p ≈⟨ solve 4 (λ p p′ P′ q → p := p′ :+ ((p :+ :- p′) :* (con (+ 1) :+ P′ :* q) :+ :- ((p :+ :- p′) :* (P′ :* q)))) PR.refl p p′ P′ q ⟩
    p′ +ₚ ((p +ₚ -ₚ p′) *ₚ (const 1# +ₚ P′ *ₚ q) +ₚ -ₚ ((p +ₚ -ₚ p′) *ₚ (P′ *ₚ q)))
      ≈⟨ +-cong (≈-refl {p′}) (+-cong (*-cong (≈-refl {p +ₚ -ₚ p′}) (≈-sym de)) (≈-refl { -ₚ ((p +ₚ -ₚ p′) *ₚ (P′ *ₚ q))})) ⟩
    p′ +ₚ ((p +ₚ -ₚ p′) *ₚ (d *ₚ e) +ₚ -ₚ ((p +ₚ -ₚ p′) *ₚ (P′ *ₚ q)))
      ≈⟨ +-cong (≈-refl {p′}) (+-cong (≈-sym (PR.*-assoc (p +ₚ -ₚ p′) d e)) (≈-refl { -ₚ ((p +ₚ -ₚ p′) *ₚ (P′ *ₚ q))})) ⟩
    p′ +ₚ (((p +ₚ -ₚ p′) *ₚ d) *ₚ e +ₚ -ₚ ((p +ₚ -ₚ p′) *ₚ (P′ *ₚ q)))
      ≈⟨ +-cong (≈-refl {p′}) (+-cong (*-cong H′ (≈-refl {e})) (≈-refl { -ₚ ((p +ₚ -ₚ p′) *ₚ (P′ *ₚ q))})) ⟩
    p′ +ₚ ((P′ *ₚ m) *ₚ e +ₚ -ₚ ((p +ₚ -ₚ p′) *ₚ (P′ *ₚ q)))
      ≈⟨ solve 6 (λ p p′ P′ m e q → p′ :+ ((P′ :* m) :* e :+ :- ((p :+ :- p′) :* (P′ :* q)))
           := p′ :+ P′ :* (m :* e :+ :- ((p :+ :- p′) :* q))) PR.refl p p′ P′ m e q ⟩
    p′ +ₚ P′ *ₚ (m *ₚ e +ₚ -ₚ ((p +ₚ -ₚ p′) *ₚ q)) ∎)
    where
    P′ = pow X k
    I = truncated-inverse k d rd
    e = proj₁ I
    q = proj₁ (proj₂ I)
    de = proj₂ (proj₂ I)
    H′ : (p +ₚ -ₚ p′) *ₚ d ≈ₚ P′ *ₚ m
    H′ = begin
      (p +ₚ -ₚ p′) *ₚ d
        ≈⟨ solve 3 (λ p p′ d → (p :+ :- p′) :* d := p :* (con (+ 1) :* (con (+ 1) :* d)) :+ :- (p′ :* (con (+ 1) :* d))) PR.refl p p′ d ⟩
      p *ₚ (const 1# *ₚ (const 1# *ₚ d)) +ₚ -ₚ (p′ *ₚ (const 1# *ₚ d))
        ≈⟨ +-cong H (≈-refl { -ₚ (p′ *ₚ (const 1# *ₚ d))}) ⟩
      (p′ *ₚ (const 1# *ₚ d) +ₚ (P′ *ₚ m) *ₚ const 1#) *ₚ const 1# +ₚ -ₚ (p′ *ₚ (const 1# *ₚ d))
        ≈⟨ solve 4 (λ p′ d P′ m → (p′ :* (con (+ 1) :* d) :+ (P′ :* m) :* con (+ 1)) :* con (+ 1) :+ :- (p′ :* (con (+ 1) :* d)) := P′ :* m) PR.refl p′ d P′ m ⟩
      P′ *ₚ m ∎

  embed-preserves : ∀ {p p′} → QC.Mod (pow X k) p p′ → ModL T (embed p) (embed p′)
  embed-preserves {p} {p′} (z , e) = embed z ,
    L.trans {embed p} {embed (p′ +ₚ pow X k *ₚ z)} {embed p′ +ᴸ T *ᴸ embed z} (embed-cong e)
      (L.trans {embed (p′ +ₚ pow X k *ₚ z)} {embed p′ +ᴸ embed (pow X k *ₚ z)} {embed p′ +ᴸ T *ᴸ embed z}
        (embed-+ p′ (pow X k *ₚ z))
        (L.+-cong {embed p′} {embed p′} {embed (pow X k *ₚ z)} {T *ᴸ embed z} (L.refl {embed p′}) (embed-* (pow X k) z)))

  private
    tr : ∀ {x y w} → ModL T x y → ModL T y w → ModL T x w
    tr {x} {y} {w} = ML.Mod-trans {T} {x} {y} {w}
    sy : ∀ {x y} → ModL T x y → ModL T y x
    sy {x} {y} = ML.Mod-sym {T} {x} {y}
    eq : ∀ {x y} → x ≈ᴸ y → ModL T x y
    eq {x} {y} = ML.≈⇒Mod {T} {x} {y}

    -- Congruence in O moves to the reductions.
    back : ∀ x y → ModL T x y → QC.Mod (pow X k) (reduce x) (reduce y)
    back x y m = embed-reflects {reduce x} {reduce y}
      (tr {embed (reduce x)} {x} {embed (reduce y)} (sy {x} {embed (reduce x)} (reduce-≡ x)) (tr {x} {y} {embed (reduce y)} m (reduce-≡ y)))

    reduce-+ : ∀ x y → QC.Mod (pow X k) (reduce (x +ᴸ y)) (reduce x +ₚ reduce y)
    reduce-+ x y = embed-reflects {reduce (x +ᴸ y)} {reduce x +ₚ reduce y}
      (tr {embed (reduce (x +ᴸ y))} {x +ᴸ y} {embed (reduce x +ₚ reduce y)} (sy {x +ᴸ y} {embed (reduce (x +ᴸ y))} (reduce-≡ (x +ᴸ y)))
        (tr {x +ᴸ y} {embed (reduce x) +ᴸ embed (reduce y)} {embed (reduce x +ₚ reduce y)}
          (ML.Mod-+ {T} {x} {embed (reduce x)} {y} {embed (reduce y)} (reduce-≡ x) (reduce-≡ y))
          (eq {embed (reduce x) +ᴸ embed (reduce y)} {embed (reduce x +ₚ reduce y)}
            (L.sym {embed (reduce x +ₚ reduce y)} {embed (reduce x) +ᴸ embed (reduce y)} (embed-+ (reduce x) (reduce y))))))

    reduce-∙ : ∀ a x → QC.Mod (pow X k) (reduce (a ∙ x)) (a · reduce x)
    reduce-∙ a x = embed-reflects {reduce (a ∙ x)} {a · reduce x}
      (tr {embed (reduce (a ∙ x))} {a ∙ x} {embed (a · reduce x)} (sy {a ∙ x} {embed (reduce (a ∙ x))} (reduce-≡ (a ∙ x)))
        (tr {a ∙ x} {c *ᴸ embed (reduce x)} {embed (a · reduce x)} (ML.Mod-* {T} c {x} {embed (reduce x)} (reduce-≡ x))
          (eq {c *ᴸ embed (reduce x)} {embed (a · reduce x)}
            (L.trans {c *ᴸ embed (reduce x)} {embed (const a *ₚ reduce x)} {embed (a · reduce x)}
              (L.sym {embed (const a *ₚ reduce x)} {c *ᴸ embed (reduce x)} (embed-* (const a) (reduce x)))
              (embed-cong (≈-trans (PR.*-comm (const a) (reduce x)) (*-const (reduce x) a)))))))
      where
      c = embed (const a)

    reduce-embed : ∀ p → QC.Mod (pow X k) (reduce (embed p)) p
    reduce-embed p = embed-reflects {reduce (embed p)} {p} (sy {embed p} {embed (reduce (embed p))} (reduce-≡ (embed p)))

  -- O/(t^k) ≅ K^k.
  local-quotient : CSL.Sys (ModL T) k
  local-quotient = record
    { coord = λ x → C.coord (reduce x)
    ; rel-≋ = λ {x} {y} → eq {x} {y}
    ; iff⇒ = λ {x} {y} m → C.iff⇒ (back x y m)
    ; iff⇐ = λ {x} {y} h → tr {x} {embed (reduce x)} {y} (reduce-≡ x)
        (tr {embed (reduce x)} {embed (reduce y)} {y} (embed-preserves {reduce x} {reduce y} (C.iff⇐ h)) (sy {y} {embed (reduce y)} (reduce-≡ y)))
    ; add = λ x y s → F.trans (C.iff⇒ (reduce-+ x y) s) (C.add (reduce x) (reduce y) s)
    ; hom = λ x a s → F.trans (C.iff⇒ (reduce-∙ a x) s) (C.hom (reduce x) a s)
    ; onto = λ y → embed (proj₁ (C.onto y)) , λ s → F.trans (C.iff⇒ (reduce-embed (proj₁ (C.onto y))) s) (proj₂ (C.onto y) s)
    }

  -- O/(t^k·u) ≅ K^k for a unit u.
  unit-quotient : ∀ {u v} → u *ᴸ v ≈ᴸ 1ᴸ → CSL.Sys (ModL (T *ᴸ u)) k
  unit-quotient {u} {v} uv = CSL.relabel (λ {x} {y} → ML.unit-factor {T} {u} {v} {x} {y} uv) (λ {x} {y} → ML.unit-unfactor {T} {u} {x} {y}) local-quotient
