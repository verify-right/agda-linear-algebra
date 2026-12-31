{-# OPTIONS --safe --without-K #-}
-- Kronecker's theorem: a monic factor of a monic polynomial has integral coefficients.
--
-- Let φ : R → B be a homomorphism of commutative rings, f ∈ R[X] monic and g ∈ B[X] monic with g ∣ φ(f) in B[X].
-- Then every coefficient of g is integral over R (`kronecker`).
--
-- Proof, by induction on n = deg g over all rings B at once. For n = 0 there is nothing to prove. For n ≥ 1 let
-- B₁ = B[x]/(g) (`Algebra.MonicQuotientRing`); B → B₁ is injective and g(x) = 0. Synthetic division
-- (`division`) gives g = (Y − x)·g₁ in B₁[Y] with g₁ monic of degree n − 1, and g₁ divides f. By induction the
-- coefficients of g₁ are integral over R. The root x of f is integral over R. The coefficients of g are
-- cᵢ = Eᵢ − x·Eᵢ₊₁, where Eᵢ are the Horner values (E₀ = g(x) = 0, Eₙ = 1, and E₁, …, E_{n−1} are the
-- coefficients of g₁), so they are integral in B₁ (`Algebra.IntegralClosure`). Integrality descends along the
-- injective homomorphism B → B₁ (`descend`). No splitting field and no symmetric functions are needed.
-- References: H. Lombardi, C. Quitté, Commutative Algebra: Constructive Methods, Springer, 2015, Chapter III, §3
--   (Kronecker's theorem), arXiv:1605.04832.
-- Related formalization: Mathlib `Polynomial.isIntegral_coeff_of_dvd`
--   (Mathlib/RingTheory/Polynomial/IsIntegral.lean); its proof uses a splitting field.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.KroneckerIntegral {a ℓa} (R : CommutativeRing a ℓa) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base as V using (Vec; []; _∷_; lookup)
import Data.Vec.Properties as VP
open import Data.List.Base as L using (List; []; _∷_)
import Data.List.Properties as LP
open import Data.Product.Base using (_,_)
open import Function.Base using (_∘_)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
import Algebra.Morphism.Construct.Composition as Comp
import Relation.Binary.PropositionalEquality as Eq
open import Data.Integer.Base using (+_)
import Polynomial.ListRing
import Polynomial.Map
import Polynomial.Multivariate
import Reduction.MonicSemantics
import Ring.IntegerSolver
import Algebra.Properties.Semiring.Exp
import Algebra.IntegralElement
import Algebra.IntegralClosure
import Algebra.MonicQuotientRing
private
  module R = CommutativeRing R

private
  -- A + X(U + (X − r)Q) = (A + rU) + (X − r)(U + XQ). Proved over an arbitrary ring and instantiated at S[X]:
  -- the solver applied at S[X] directly makes Agda compute with the coefficient lists.
  horner-identity : ∀ {s ℓs} (T : CommutativeRing s ℓs) → let open CommutativeRing T in
    ∀ A U r X Q → A + X * (U + (X + - r) * Q) ≈ (A + r * U) + (X + - r) * (U + X * Q)
  horner-identity T = solve 5 (λ A U r X Q → A :+ X :* (U :+ (X :+ (:- r)) :* Q) := (A :+ r :* U) :+ (X :+ (:- r)) :* (U :+ X :* Q))
    (CommutativeRing.refl T)
    where open Ring.IntegerSolver T using (solve; _:=_; _:+_; _:*_; :-_)

------------------------------------------------------------------------
-- Synthetic division of a monic polynomial by X − r, over any commutative ring S.

module Synthetic {s ℓs} (S : CommutativeRing s ℓs) where
  private module S = CommutativeRing S
  open Polynomial.ListRing S
  open Reduction.MonicSemantics S using (monic) public
  private
    module P = CommutativeRing polyRing
    module C = Algebra.Morphism.Structures.IsRingHomomorphism (Polynomial.Multivariate.const-hom S S)

  -- Lower coefficients of the quotient: the Horner values of the upper parts of c at r.
  quot : ∀ {k} → Vec S.Carrier (suc k) → S.Carrier → Vec S.Carrier k
  quot (c₀ ∷ []) r = []
  quot (c₀ ∷ c₁ ∷ cs) r = eval (monic (c₁ ∷ cs)) r ∷ quot (c₁ ∷ cs) r

  -- X − r.
  Yr : S.Carrier → Poly
  Yr r = X +ₚ -ₚ const r

  private

    -- One Horner step: from p = p(r) + (X − r)·q to a ∷ p = (a ∷ p)(r) + (X − r)·(p(r) ∷ q).
    step : ∀ a p q r → p ≈ₚ const (eval p r) +ₚ Yr r *ₚ q →
      (a ∷ p) ≈ₚ const (eval (a ∷ p) r) +ₚ Yr r *ₚ (eval p r ∷ q)
    step a p q r e = begin
      a ∷ p                                          ≈⟨ cons-decompose a p ⟩
      const a +ₚ X *ₚ p                              ≈⟨ P.+-congˡ {const a} (P.*-congˡ {X} e) ⟩
      const a +ₚ X *ₚ (const u +ₚ Yr r *ₚ q)
        ≈⟨ horner-identity polyRing (const a) (const u) (const r) X q ⟩
      (const a +ₚ const r *ₚ const u) +ₚ Yr r *ₚ (const u +ₚ X *ₚ q)
        ≈⟨ P.+-cong {const a +ₚ const r *ₚ const u} {const (a S.+ r S.* u)} hom (P.*-congˡ {Yr r} (P.sym (cons-decompose u q))) ⟩
      const (a S.+ r S.* u) +ₚ Yr r *ₚ (u ∷ q)        ∎
      where
      open import Relation.Binary.Reasoning.Setoid P.setoid
      u = eval p r
      hom : const a +ₚ const r *ₚ const u ≈ₚ const (a S.+ r S.* u)
      hom = P.sym (P.trans (C.+-homo a (r S.* u)) (P.+-congˡ {const a} (C.*-homo r u)))

    one≈ : ∀ r → eval (S.1# ∷ []) r S.≈ S.1#
    one≈ r = S.trans (S.+-congˡ (S.zeroʳ r)) (S.+-identityʳ S.1#)

  -- monic c = c(r) + (X − r)·monic (quot c r).
  division : ∀ {k} (c : Vec S.Carrier (suc k)) r →
    monic c ≈ₚ const (eval (monic c) r) +ₚ Yr r *ₚ monic (quot c r)
  division (c₀ ∷ []) r = P.trans (step c₀ (S.1# ∷ []) [] r base)
    (P.+-congˡ {const (eval (monic (c₀ ∷ [])) r)} (P.*-congˡ {Yr r} (cons-cong (one≈ r) (≈-refl {[]}))))
    where
    base : (S.1# ∷ []) ≈ₚ const (eval (S.1# ∷ []) r) +ₚ Yr r *ₚ []
    base = P.trans (cons-cong (S.sym (one≈ r)) (≈-refl {[]})) (P.trans (P.sym (P.+-identityʳ (const e)))
      (P.+-congˡ {const e} (P.sym (P.zeroʳ (Yr r)))))
      where e = eval (S.1# ∷ []) r
  division (c₀ ∷ c₁ ∷ cs) r = step c₀ (monic (c₁ ∷ cs)) (monic (quot (c₁ ∷ cs) r)) r (division (c₁ ∷ cs) r)

------------------------------------------------------------------------
-- Facts about one ring S over R.

module Over {s ℓs} (S : CommutativeRing s ℓs) (ψ : R.Carrier → CommutativeRing.Carrier S)
  (hom : IsRingHomomorphism R.rawRing (CommutativeRing.rawRing S) ψ) where
  private module S = CommutativeRing S
  open Polynomial.ListRing S using (eval)
  open Synthetic S using (monic; quot)
  open Algebra.IntegralElement R S ψ hom using (Integral; Root; xpow; hval)
  open Algebra.IntegralClosure R S ψ hom using (integral-+; integral-*; integral-neg; integral-φ; integral-resp; integral-trans)
  open Algebra.Properties.Semiring.Exp (CommutativeRing.semiring (Polynomial.ListRing.polyRing S)) using (_^_)
  private module ψ = IsRingHomomorphism hom
  open Ring.IntegerSolver S using (solve; _:=_; _:+_; _:*_; :-_; con)

  -- f(z) for the image of a monic f = monic d ∈ R[X] is the monic relation of `Root`.
  eval-monic : ∀ {m} (d : Vec R.Carrier m) z →
    eval (L.map ψ (Reduction.MonicSemantics.monic R d)) z S.≈ xpow z m S.+ hval (ψ ∘ lookup d) z
  eval-monic [] z = S.+-cong ψ.1#-homo (S.zeroʳ z)
  eval-monic {suc m} (d₀ ∷ d) z = S.trans {j = ψ d₀ S.+ z S.* (xpow z m S.+ hval (ψ ∘ lookup d) z)} (S.+-congˡ (S.*-congˡ (eval-monic d z)))
    (solve 4 (λ D Z P H → D :+ Z :* (P :+ H) := Z :* P :+ (D :+ Z :* H)) S.refl (ψ d₀) z (xpow z m) (hval (ψ ∘ lookup d) z))

  private
    one-integral : ∀ z → Integral (eval (S.1# ∷ []) z)
    one-integral z = integral-resp (S.trans ψ.1#-homo (S.sym (S.trans (S.+-congˡ (S.zeroʳ z)) (S.+-identityʳ S.1#))))
      (integral-φ R.1#)

    -- a = (a ∷ p)(z) − z·p(z).
    peel : ∀ a p z → Integral z → Integral (eval (a ∷ p) z) → Integral (eval p z) → Integral a
    peel a p z iz ie ip = integral-resp (solve 3 (λ A Z P → (A :+ Z :* P) :+ (:- (Z :* P)) := A) S.refl a z (eval p z))
      (integral-+ ie (integral-neg (integral-* iz ip)))

  xpow-cong : ∀ {y y′} e → y S.≈ y′ → xpow y e S.≈ xpow y′ e
  xpow-cong zero h = S.refl
  xpow-cong (suc e) h = S.*-cong h (xpow-cong e h)

  -- Evaluation of a power.
  eval-pow : ∀ p e z → eval (p ^ e) z S.≈ xpow (eval p z) e
  eval-pow p zero z = S.trans (S.+-congˡ (S.zeroʳ z)) (S.+-identityʳ S.1#)
  eval-pow p (suc e) z = S.trans (Polynomial.ListRing.eval-* S p (p ^ e) z) (S.*-congˡ (eval-pow p e z))

  private
    xpow-one : ∀ e → xpow S.1# e S.≈ S.1#
    xpow-one zero = S.refl
    xpow-one (suc e) = S.trans (S.*-identityˡ _) (xpow-one e)

    hval-zero : ∀ {k} y → hval {k} (λ _ → ψ R.0#) y S.≈ S.0#
    hval-zero {zero} y = S.refl
    hval-zero {suc k} y = S.trans (S.+-cong ψ.0#-homo (S.trans (S.*-congˡ (hval-zero {k} y)) (S.zeroʳ y))) (S.+-identityʳ S.0#)

  -- If f(z)ᵉ = 0 for a monic f ∈ R[X], then z is integral: f(z) is a root of Yᵉ, and z is a root of f(X) − f(z),
  -- a monic polynomial with integral coefficients (`integral-trans`).
  root-of-power : ∀ {m} (d : Vec R.Carrier m) z e →
    xpow (eval (L.map ψ (Reduction.MonicSemantics.monic R d)) z) e S.≈ S.0# → Integral z
  root-of-power [] z e h = zero , (λ ()) , S.trans (S.+-identityʳ S.1#) (S.trans (S.sym (xpow-one e))
    (S.trans (xpow-cong e (S.sym (S.trans (S.+-cong ψ.1#-homo (S.zeroʳ z)) (S.+-identityʳ S.1#)))) h))
  root-of-power {suc m} (d₀ ∷ d) z e h = integral-trans c′ z root coeff
    where
    y = eval (L.map ψ (Reduction.MonicSemantics.monic R (d₀ ∷ d))) z
    H = hval (ψ ∘ lookup d) z
    iy : Integral y
    iy = e , (λ _ → R.0#) , S.trans (S.+-congˡ (hval-zero {e} y)) (S.trans (S.+-identityʳ (xpow y e)) h)
    c′ : Fin (suc m) → S.Carrier
    c′ zero = ψ d₀ S.+ S.- y
    c′ (suc i) = ψ (lookup d i)
    root : Root c′ z
    root = S.trans (S.+-congˡ (S.+-congʳ (S.+-congˡ (S.-‿cong (eval-monic (d₀ ∷ d) z)))))
      (solve 4 (λ P D Z H → P :+ ((D :+ (:- (P :+ (D :+ Z :* H)))) :+ Z :* H) := con (+ 0)) S.refl (xpow z (suc m)) (ψ d₀) z H)
    coeff : ∀ i → Integral (c′ i)
    coeff zero = integral-+ (integral-φ d₀) (integral-neg iy)
    coeff (suc i) = integral-φ (lookup d i)

  -- If z, c(z) and the coefficients of quot c z are integral, so are the coefficients of c.
  coefficients : ∀ {k} (c : Vec S.Carrier (suc k)) z → Integral z → Integral (eval (monic c) z) →
    (∀ j → Integral (lookup (quot c z) j)) → ∀ i → Integral (lookup c i)
  coefficients (c₀ ∷ []) z iz ie iq zero = peel c₀ (S.1# ∷ []) z iz ie (one-integral z)
  coefficients (c₀ ∷ c₁ ∷ cs) z iz ie iq zero = peel c₀ (monic (c₁ ∷ cs)) z iz ie (iq zero)
  coefficients (c₀ ∷ c₁ ∷ cs) z iz ie iq (suc i) = coefficients (c₁ ∷ cs) z iz (iq zero) (iq ∘ suc) i

------------------------------------------------------------------------
-- Integrality descends along an injective homomorphism of R-algebras.

module Descend {b ℓb q ℓq} (B : CommutativeRing b ℓb) (Q : CommutativeRing q ℓq)
  (φ : R.Carrier → CommutativeRing.Carrier B) (hom : IsRingHomomorphism R.rawRing (CommutativeRing.rawRing B) φ)
  (ι : CommutativeRing.Carrier B → CommutativeRing.Carrier Q)
  (ι-hom : IsRingHomomorphism (CommutativeRing.rawRing B) (CommutativeRing.rawRing Q) ι)
  (ι-injective : ∀ {u v} → CommutativeRing._≈_ Q (ι u) (ι v) → CommutativeRing._≈_ B u v)
  -- Any proof that ι ∘ φ is a homomorphism, normally the composite; a parameter, so that callers' types match.
  (hom′ : IsRingHomomorphism R.rawRing (CommutativeRing.rawRing Q) (ι ∘ φ)) where
  private
    module B = CommutativeRing B
    module Q = CommutativeRing Q
    module ι = IsRingHomomorphism ι-hom
    module IB = Algebra.IntegralElement R B φ hom
    module IQ = Algebra.IntegralElement R Q (ι ∘ φ) hom′

    xpow-ι : ∀ z k → IQ.xpow (ι z) k Q.≈ ι (IB.xpow z k)
    xpow-ι z zero = Q.sym ι.1#-homo
    xpow-ι z (suc k) = Q.trans (Q.*-congˡ (xpow-ι z k)) (Q.sym (ι.*-homo z _))

    hval-ι : ∀ {k} (e : Fin k → B.Carrier) z → IQ.hval (ι ∘ e) (ι z) Q.≈ ι (IB.hval e z)
    hval-ι {zero} e z = Q.sym ι.0#-homo
    hval-ι {suc k} e z = Q.trans (Q.+-congˡ (Q.trans (Q.*-congˡ (hval-ι (e ∘ suc) z)) (Q.sym (ι.*-homo z _))))
      (Q.sym (ι.+-homo (e zero) _))

  descend : ∀ {z} → IQ.Integral (ι z) → IB.Integral z
  descend {z} (d , e , rt) = d , e , ι-injective (Q.trans (ι.+-homo _ _)
    (Q.trans (Q.+-cong (Q.sym (xpow-ι z d)) (Q.sym (hval-ι (φ ∘ e) z))) (Q.trans rt (Q.sym ι.0#-homo))))

------------------------------------------------------------------------
-- Kronecker's theorem.

private
  module Image {b ℓb q ℓq} (B : CommutativeRing b ℓb) (Q : CommutativeRing q ℓq)
    (ι : CommutativeRing.Carrier B → CommutativeRing.Carrier Q)
    (ι-hom : IsRingHomomorphism (CommutativeRing.rawRing B) (CommutativeRing.rawRing Q) ι) where
    module PB = Polynomial.ListRing B
    module PQ = Polynomial.ListRing Q
    module PQR = CommutativeRing PQ.polyRing
    module Mp = Polynomial.Map B Q ι ι-hom
    open Algebra.Properties.Semiring.Exp (CommutativeRing.semiring PB.polyRing) using () renaming (_^_ to _^ᴮ_)
    open Algebra.Properties.Semiring.Exp (CommutativeRing.semiring PQ.polyRing) using () renaming (_^_ to _^Q_)

    -- The image of monic c is monic (map ι c).
    map-monic : ∀ {n} (c : Vec (CommutativeRing.Carrier B) n) →
      L.map ι (Reduction.MonicSemantics.monic B c) PQ.≈ₚ Reduction.MonicSemantics.monic Q (V.map ι c)
    map-monic [] = PQ.cons-cong (IsRingHomomorphism.1#-homo ι-hom) (PQ.≈-refl {[]})
    map-monic (c₀ ∷ c) = PQ.cons-cong (CommutativeRing.refl Q) (map-monic c)

    map-^ : ∀ p e → L.map ι (p ^ᴮ e) PQ.≈ₚ L.map ι p ^Q e
    map-^ p zero = PQ.cons-cong (IsRingHomomorphism.1#-homo ι-hom) (PQ.≈-refl {[]})
    map-^ p (suc e) = PQR.trans (Mp.map-* p (p ^ᴮ e)) (PQR.*-congˡ {L.map ι p} (map-^ p e))

kronecker : ∀ {b ℓb} (B : CommutativeRing b ℓb) (φ : R.Carrier → CommutativeRing.Carrier B)
  (hom : IsRingHomomorphism R.rawRing (CommutativeRing.rawRing B) φ) {m} (d : Vec R.Carrier m) e {n}
  (c : Vec (CommutativeRing.Carrier B) n) →
  let open Algebra.Properties.Semiring.Exp (CommutativeRing.semiring (Polynomial.ListRing.polyRing B)) using (_^_) in
  Polynomial.ListRing._∣_ B (Reduction.MonicSemantics.monic B c) (L.map φ (Reduction.MonicSemantics.monic R d) ^ e) →
  ∀ i → Algebra.IntegralElement.Integral R B φ hom (lookup c i)
kronecker B φ hom d e {suc k} c (Polynomial.ListRing.divides q eq) i =
  Descend.descend B Ring φ hom ι ι-hom ι-injective hom′ (IC.integral-resp (≡⇒≈ (VP.lookup-map i ι c)) (ι-coefficients i))
  where
  open Algebra.MonicQuotientRing B c
  module Q = CommutativeRing Ring
  module PQ = Polynomial.ListRing Ring
  module PQR = CommutativeRing PQ.polyRing
  open Algebra.Properties.Semiring.Exp (CommutativeRing.semiring PQ.polyRing) using () renaming (_^_ to _^Q_)
  open Algebra.Properties.Semiring.Exp (CommutativeRing.semiring (Polynomial.ListRing.polyRing B)) using (_^_)
  open Synthetic Ring using (monic; quot; division; Yr)
  open Image B Ring ι ι-hom using (map-monic; map-^)
  φ′ = ι ∘ φ
  hom′ = Comp.isRingHomomorphism Q.trans hom ι-hom
  module IC = Algebra.IntegralClosure R Ring φ′ hom′
  module IE = Algebra.IntegralElement R Ring φ′ hom′
  module O = Over Ring φ′ hom′

  ≡⇒≈ : ∀ {u v} → u Eq.≡ v → u Q.≈ v
  ≡⇒≈ Eq.refl = Q.refl

  F = Reduction.MonicSemantics.monic R d
  P₀ = L.map φ F
  cQ = V.map ι c
  c₁ = quot cQ x

  -- The image of P₀ in B₁[Y] is f with coefficients mapped by φ′.
  composed : L.map φ′ F PQ.≈ₚ mapP P₀
  composed = Eq.subst (λ t → t PQ.≈ₚ mapP P₀) (Eq.sym (LP.map-∘ F)) PQ.≈-refl

  -- g(x) = 0 for the image of g.
  E₀ : PQ.eval (monic cQ) x Q.≈ Q.0#
  E₀ = Q.trans (PQ.eval-cong x (PQR.sym (map-monic c))) root

  -- g = (Y − x)·g₁ in B₁[Y].
  factor : monic cQ PQ.≈ₚ Yr x PQ.*ₚ monic c₁
  factor = PQR.trans (division cQ x) (PQR.trans
    (PQR.+-congʳ {Yr x PQ.*ₚ monic c₁} {PQ.const (PQ.eval (monic cQ) x)} {[]} (PQ.coeffs λ { zero → E₀ ; (suc n) → Q.refl }))
    (PQR.+-identityˡ (Yr x PQ.*ₚ monic c₁)))

  image : L.map φ′ F ^Q e PQ.≈ₚ (mapP q PQ.*ₚ Yr x) PQ.*ₚ monic c₁
  image = begin
    L.map φ′ F ^Q e                       ≈⟨ ^-cong composed e ⟩
    mapP P₀ ^Q e                          ≈⟨ PQR.sym (map-^ P₀ e) ⟩
    mapP (P₀ ^ e)                         ≈⟨ Map′.map-cong eq ⟩
    mapP (q PB*ₚ g)                       ≈⟨ Map′.map-* q g ⟩
    mapP q PQ.*ₚ mapP g                   ≈⟨ PQR.*-congˡ {mapP q} (PQR.trans (map-monic c) factor) ⟩
    mapP q PQ.*ₚ (Yr x PQ.*ₚ monic c₁)     ≈⟨ PQR.sym (PQR.*-assoc (mapP q) (Yr x) (monic c₁)) ⟩
    (mapP q PQ.*ₚ Yr x) PQ.*ₚ monic c₁     ∎
    where
    open import Relation.Binary.Reasoning.Setoid PQR.setoid
    open Polynomial.ListRing B using () renaming (_*ₚ_ to _PB*ₚ_)
    ^-cong : ∀ {u v} → u PQ.≈ₚ v → ∀ n → u ^Q n PQ.≈ₚ v ^Q n
    ^-cong h zero = PQ.≈-refl
    ^-cong {u} {v} h (suc n) = PQR.*-cong {u} {v} {u ^Q n} {v ^Q n} h (^-cong h n)

  ih : ∀ j → IE.Integral (lookup c₁ j)
  ih = kronecker Ring φ′ hom′ d e c₁ (PQ.divides (mapP q PQ.*ₚ Yr x) image)

  -- f(x)ᵉ = 0, so x is integral.
  x-integral : IE.Integral x
  x-integral = O.root-of-power d x e (begin
    IE.xpow (PQ.eval (L.map φ′ F) x) e  ≈⟨ O.xpow-cong e (PQ.eval-cong x composed) ⟩
    IE.xpow (PQ.eval (mapP P₀) x) e     ≈⟨ Q.sym (O.eval-pow (mapP P₀) e x) ⟩
    PQ.eval (mapP P₀ ^Q e) x           ≈⟨ PQ.eval-cong x (PQR.sym (map-^ P₀ e)) ⟩
    PQ.eval (mapP (P₀ ^ e)) x          ≈⟨ root-of-multiple q eq ⟩
    Q.0#                               ∎)
    where open import Relation.Binary.Reasoning.Setoid Q.setoid

  ι-coefficients : ∀ j → IE.Integral (lookup cQ j)
  ι-coefficients = O.coefficients cQ x x-integral
    (IC.integral-resp (Q.trans (IsRingHomomorphism.0#-homo hom′) (Q.sym E₀)) (IC.integral-φ R.0#)) ih
