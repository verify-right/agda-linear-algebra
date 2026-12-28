{-# OPTIONS --safe --without-K #-}
-- The residual of a Schur extension.
--
-- For a biorthogonal system L (Arithmetic.BiorthogonalExtension), the residual is res L x = x − Σ qₛ(x) wₛ. Extending L
-- by a new pair (q, w) and replacing wₛ by wₛ − q(wₛ)·w (`upd`) changes the residual by one rank-one term:
--
--     res ((q, w) ∷ upd q w L) x  =  res L x − q(res L x)·w.          (`res-ext`)
--
-- With w = d·res L u and q(res L u)·d = 1 this gives res′ u = 0 (`res-ext-self`), and res′ x = 0 whenever res L x = 0
-- (`res-ext-keeps`). So the vectors on which the residual vanishes (the span of the dual vectors) only grow along the
-- greedy construction, and the column u just chosen lies in it.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.BiorthogonalResidual {c ℓ m ℓm} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) m ℓm)
  (let module K = CommutativeRing R)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R renaming (setoid to Ksetoid)
open LeftModule V renaming (Carrierᴹ to Vec)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Arithmetic.BiorthogonalExtension R V inv
open import Arithmetic.FlushState R V inv using (Span; gen; span0; span+; span*; span≈; res-affine)
import Relation.Binary.Reasoning.Setoid Ksetoid as KR
import Relation.Binary.Reasoning.Setoid ≈ᴹ-setoid as VR
import Algebra.Properties.CommutativeSemigroup as CS
open import Algebra.Bundles using (CommutativeMonoid)
open CS (CommutativeMonoid.commutativeSemigroup +ᴹ-commutativeMonoid) using (medial)
open import Algebra.Properties.Ring (CommutativeRing.ring R) using (-‿distribˡ-*; -‿distribʳ-*; -1*x≈-x; -‿+-comm)

private
  -- (−1)·y = −y and its use as a coefficient of w.
  neg1w : ∀ s (w : Vec) → (- 1#) *ₗ (s *ₗ w) ≈ᴹ (- s) *ₗ w
  neg1w s w = ≈ᴹ-trans (≈ᴹ-sym (*ₗ-assoc (- 1#) s w)) (*ₗ-cong (-1*x≈-x s) ≈ᴹ-refl)

-- Zero residual propagates to spans (used for freshness of greedy columns).
-- `res-span`: if res L vanishes on a generating set G, it vanishes on Span G.
-- `fresh-schur`: if q(res L u)·d = 1 then u lies outside every Span G on whose generators res L vanishes.

-- Σ qₛ(x)·(wₛ − q(wₛ)·w) = proj L x − q(proj L x)·w.
proj-upd : ∀ {q} → Lin q → ∀ {L} → LinAll L → ∀ w x →
           proj (upd q w L) x ≈ᴹ proj L x +ᴹ (- q (proj L x)) *ₗ w
proj-upd {q} lq {[]} [] w x = let open VR in
  ≈ᴹ-sym (begin
    0ᴹ +ᴹ (- q 0ᴹ) *ₗ w ≈⟨ +ᴹ-congˡ (*ₗ-cong (-‿cong (q-0 lq)) ≈ᴹ-refl) ⟩
    0ᴹ +ᴹ (- 0#) *ₗ w ≈⟨ +ᴹ-congˡ (*ₗ-cong neg0 ≈ᴹ-refl) ⟩
    0ᴹ +ᴹ 0# *ₗ w ≈⟨ +ᴹ-congˡ (*ₗ-zeroˡ w) ⟩
    0ᴹ +ᴹ 0ᴹ ≈⟨ +ᴹ-identityˡ 0ᴹ ⟩
    0ᴹ ∎)
  where neg0 : - 0# ≈ 0#
        neg0 = let open KR in begin - 0# ≈⟨ sym (+-identityˡ _) ⟩ 0# + - 0# ≈⟨ -‿inverseʳ 0# ⟩ 0# ∎
proj-upd {q} lq {(q′ , w′) ∷ L} (l′ ∷ ls) w x = let open VR in begin
  q′ x *ₗ (w′ +ᴹ (- q w′) *ₗ w) +ᴹ proj (upd q w L) x
    ≈⟨ +ᴹ-cong (*ₗ-distribˡ (q′ x) w′ ((- q w′) *ₗ w)) (proj-upd lq ls w x) ⟩
  (q′ x *ₗ w′ +ᴹ q′ x *ₗ ((- q w′) *ₗ w)) +ᴹ (proj L x +ᴹ (- q (proj L x)) *ₗ w)
    ≈⟨ medial _ _ _ _ ⟩
  (q′ x *ₗ w′ +ᴹ proj L x) +ᴹ (q′ x *ₗ ((- q w′) *ₗ w) +ᴹ (- q (proj L x)) *ₗ w)
    ≈⟨ +ᴹ-congˡ (+ᴹ-congʳ (≈ᴹ-sym (*ₗ-assoc (q′ x) (- q w′) w))) ⟩
  (q′ x *ₗ w′ +ᴹ proj L x) +ᴹ ((q′ x * (- q w′)) *ₗ w +ᴹ (- q (proj L x)) *ₗ w)
    ≈⟨ +ᴹ-congˡ (≈ᴹ-sym (*ₗ-distribʳ w _ _)) ⟩
  (q′ x *ₗ w′ +ᴹ proj L x) +ᴹ (q′ x * (- q w′) + (- q (proj L x))) *ₗ w
    ≈⟨ +ᴹ-congˡ (*ₗ-cong coeff ≈ᴹ-refl) ⟩
  (q′ x *ₗ w′ +ᴹ proj L x) +ᴹ (- q (q′ x *ₗ w′ +ᴹ proj L x)) *ₗ w ∎
  where
    open Lin lq
    coeff : q′ x * (- q w′) + (- q (proj L x)) ≈ - q (q′ x *ₗ w′ +ᴹ proj L x)
    coeff = let open KR in begin
      q′ x * (- q w′) + (- q (proj L x)) ≈⟨ +-cong (sym (-‿distribʳ-* (q′ x) (q w′))) refl ⟩
      - (q′ x * q w′) + (- q (proj L x)) ≈⟨ -‿+-comm _ _ ⟩
      - (q′ x * q w′ + q (proj L x)) ≈⟨ -‿cong (sym (+-cong (q-smul (q′ x) w′) refl)) ⟩
      - (q (q′ x *ₗ w′) + q (proj L x)) ≈⟨ -‿cong (sym (q-add _ _)) ⟩
      - q (q′ x *ₗ w′ +ᴹ proj L x) ∎

-- q(res L x) = q x − q(proj L x).
q-res : ∀ {q} → Lin q → ∀ L x → q (res L x) ≈ q x + (- q (proj L x))
q-res {q} lq L x = let open KR in begin
  q (x +ᴹ (- 1#) *ₗ proj L x) ≈⟨ q-comb lq x (- 1#) (proj L x) ⟩
  q x + (- 1#) * q (proj L x) ≈⟨ +-cong refl (-1*x≈-x _) ⟩
  q x + (- q (proj L x)) ∎

-- The residual of the extended system.
res-ext : ∀ {q} → Lin q → ∀ {L} → LinAll L → ∀ w x →
          res ((q , w) ∷ upd q w L) x ≈ᴹ res L x +ᴹ (- q (res L x)) *ₗ w
res-ext {q} lq {L} ls w x = let open VR in begin
  x +ᴹ (- 1#) *ₗ (q x *ₗ w +ᴹ proj (upd q w L) x)
    ≈⟨ +ᴹ-congˡ (*ₗ-cong refl (+ᴹ-congˡ (proj-upd lq ls w x))) ⟩
  x +ᴹ (- 1#) *ₗ (q x *ₗ w +ᴹ (P +ᴹ (- t) *ₗ w))
    ≈⟨ +ᴹ-congˡ (*ₗ-cong refl swap) ⟩
  x +ᴹ (- 1#) *ₗ (P +ᴹ (q x *ₗ w +ᴹ (- t) *ₗ w))
    ≈⟨ +ᴹ-congˡ (*ₗ-cong refl (+ᴹ-congˡ (≈ᴹ-sym (*ₗ-distribʳ w (q x) (- t))))) ⟩
  x +ᴹ (- 1#) *ₗ (P +ᴹ (q x + - t) *ₗ w)
    ≈⟨ +ᴹ-congˡ (*ₗ-distribˡ (- 1#) P _) ⟩
  x +ᴹ ((- 1#) *ₗ P +ᴹ (- 1#) *ₗ ((q x + - t) *ₗ w))
    ≈⟨ ≈ᴹ-sym (+ᴹ-assoc x _ _) ⟩
  (x +ᴹ (- 1#) *ₗ P) +ᴹ (- 1#) *ₗ ((q x + - t) *ₗ w)
    ≈⟨ +ᴹ-congˡ (neg1w _ w) ⟩
  (x +ᴹ (- 1#) *ₗ P) +ᴹ (- (q x + - t)) *ₗ w
    ≈⟨ +ᴹ-congˡ (*ₗ-cong (-‿cong (sym (q-res lq L x))) ≈ᴹ-refl) ⟩
  res L x +ᴹ (- q (res L x)) *ₗ w ∎
  where
    P = proj L x
    t = q P
    swap : ∀ {a b c : Vec} → a +ᴹ (b +ᴹ c) ≈ᴹ b +ᴹ (a +ᴹ c)
    swap {a} {b} {c} = ≈ᴹ-trans (≈ᴹ-sym (+ᴹ-assoc a b c))
      (≈ᴹ-trans (+ᴹ-congʳ (+ᴹ-comm a b)) (+ᴹ-assoc b a c))

-- The column u just chosen lies in the span of the new dual vectors.
res-ext-self : ∀ {q} → Lin q → ∀ {L} → LinAll L → ∀ u d → q (res L u) * d ≈ 1# →
               res ((q , d *ₗ res L u) ∷ upd q (d *ₗ res L u) L) u ≈ᴹ 0ᴹ
res-ext-self {q} lq {L} ls u d cd = let open VR in begin
  res ((q , d *ₗ r) ∷ upd q (d *ₗ r) L) u ≈⟨ res-ext lq ls (d *ₗ r) u ⟩
  r +ᴹ (- q r) *ₗ (d *ₗ r) ≈⟨ +ᴹ-congˡ (≈ᴹ-sym (*ₗ-assoc (- q r) d r)) ⟩
  r +ᴹ ((- q r) * d) *ₗ r ≈⟨ +ᴹ-congˡ (*ₗ-cong (sym (-‿distribˡ-* (q r) d)) ≈ᴹ-refl) ⟩
  r +ᴹ (- (q r * d)) *ₗ r ≈⟨ +ᴹ-congˡ (*ₗ-cong (-‿cong cd) ≈ᴹ-refl) ⟩
  r +ᴹ (- 1#) *ₗ r ≈⟨ +ᴹ-congˡ (*ₗ-cong refl ≈ᴹ-refl) ⟩
  r +ᴹ (- 1#) *ₗ r ≈⟨ ≈ᴹ-trans (+ᴹ-congʳ (≈ᴹ-sym (*ₗ-identityˡ r))) (≈ᴹ-trans (≈ᴹ-sym (*ₗ-distribʳ r 1# (- 1#))) (≈ᴹ-trans (*ₗ-cong (-‿inverseʳ 1#) ≈ᴹ-refl) (*ₗ-zeroˡ r))) ⟩
  0ᴹ ∎
  where r = res L u

-- A vector with zero residual keeps zero residual after the extension.
res-ext-keeps : ∀ {q} → Lin q → ∀ {L} → LinAll L → ∀ w x → res L x ≈ᴹ 0ᴹ →
                res ((q , w) ∷ upd q w L) x ≈ᴹ 0ᴹ
res-ext-keeps {q} lq {L} ls w x z = let open VR in begin
  res ((q , w) ∷ upd q w L) x ≈⟨ res-ext lq ls w x ⟩
  res L x +ᴹ (- q (res L x)) *ₗ w ≈⟨ +ᴹ-cong z (*ₗ-cong (-‿cong (≈-trans (q-cong z) (q-0 lq))) ≈ᴹ-refl) ⟩
  0ᴹ +ᴹ (- 0#) *ₗ w ≈⟨ +ᴹ-congˡ (≈ᴹ-trans (*ₗ-cong neg0 ≈ᴹ-refl) (*ₗ-zeroˡ w)) ⟩
  0ᴹ +ᴹ 0ᴹ ≈⟨ +ᴹ-identityˡ 0ᴹ ⟩
  0ᴹ ∎
  where
    open Lin lq using (q-cong)
    ≈-trans = CommutativeRing.trans R
    neg0 : - 0# ≈ 0#
    neg0 = let open KR in begin - 0# ≈⟨ sym (+-identityˡ _) ⟩ 0# + - 0# ≈⟨ -‿inverseʳ 0# ⟩ 0# ∎

proj-cong : ∀ L {x y} → LinAll L → x ≈ᴹ y → proj L x ≈ᴹ proj L y
proj-cong [] [] e = ≈ᴹ-refl
proj-cong ((q , w) ∷ L) (l ∷ ls) e = +ᴹ-cong (*ₗ-cong (Lin.q-cong l e) ≈ᴹ-refl) (proj-cong L ls e)

res-cong : ∀ L {x y} → LinAll L → x ≈ᴹ y → res L x ≈ᴹ res L y
res-cong L ls e = +ᴹ-cong e (*ₗ-cong refl (proj-cong L ls e))

proj-0 : ∀ L → LinAll L → proj L 0ᴹ ≈ᴹ 0ᴹ
proj-0 [] [] = ≈ᴹ-refl
proj-0 ((q , w) ∷ L) (l ∷ ls) =
  ≈ᴹ-trans (+ᴹ-cong (≈ᴹ-trans (*ₗ-cong (q-0 l) ≈ᴹ-refl) (*ₗ-zeroˡ w)) (proj-0 L ls)) (+ᴹ-identityˡ 0ᴹ)

res-0 : ∀ L → LinAll L → res L 0ᴹ ≈ᴹ 0ᴹ
res-0 L ls = ≈ᴹ-trans (+ᴹ-cong ≈ᴹ-refl (≈ᴹ-trans (*ₗ-cong refl (proj-0 L ls)) (*ₗ-zeroʳ (- 1#)))) (+ᴹ-identityˡ 0ᴹ)

res-span : ∀ {g} {G : Vec → Set g} {L} → LinAll L → (∀ {x} → G x → res L x ≈ᴹ 0ᴹ) →
           ∀ {x} → Span G x → res L x ≈ᴹ 0ᴹ
res-span ls h (gen g) = h g
res-span {L = L} ls h span0 = res-0 L ls
res-span {L = L} ls h (span+ {x} {y} a b) = let open VR in begin
  res L (x +ᴹ y) ≈⟨ res-cong L ls (+ᴹ-congˡ (≈ᴹ-sym (*ₗ-identityˡ y))) ⟩
  res L (x +ᴹ 1# *ₗ y) ≈⟨ res-affine ls x 1# y ⟩
  res L x +ᴹ 1# *ₗ res L y ≈⟨ +ᴹ-cong (res-span ls h a) (≈ᴹ-trans (*ₗ-cong refl (res-span ls h b)) (*ₗ-zeroʳ 1#)) ⟩
  0ᴹ +ᴹ 0ᴹ ≈⟨ +ᴹ-identityˡ 0ᴹ ⟩
  0ᴹ ∎
res-span {L = L} ls h (span* {x} a s) = let open VR in begin
  res L (a *ₗ x) ≈⟨ res-cong L ls (≈ᴹ-sym (+ᴹ-identityˡ _)) ⟩
  res L (0ᴹ +ᴹ a *ₗ x) ≈⟨ res-affine ls 0ᴹ a x ⟩
  res L 0ᴹ +ᴹ a *ₗ res L x ≈⟨ +ᴹ-cong (res-0 L ls) (≈ᴹ-trans (*ₗ-cong refl (res-span ls h s)) (*ₗ-zeroʳ a)) ⟩
  0ᴹ +ᴹ 0ᴹ ≈⟨ +ᴹ-identityˡ 0ᴹ ⟩
  0ᴹ ∎
res-span {L = L} ls h (span≈ e s) = ≈ᴹ-trans (≈ᴹ-sym (res-cong L ls e)) (res-span ls h s)

-- A Schur pivot is fresh: q(res L u)·d = 1 and res L = 0 on G imply u ∉ Span G.
fresh-schur : ¬ (1# ≈ 0#) → ∀ {g} {G : Vec → Set g} {q L} → Lin q → LinAll L → (∀ {x} → G x → res L x ≈ᴹ 0ᴹ) →
              ∀ u d → q (res L u) * d ≈ 1# → ¬ Span G u
fresh-schur 1≢0 {q = q} {L = L} lq ls h u d cd s = 1≢0 (let open KR in begin
  1# ≈⟨ sym cd ⟩
  q r * d ≈⟨ *-congʳ (trans (Lin.q-cong lq (res-span ls h s)) (q-0 lq)) ⟩
  0# * d ≈⟨ zeroˡ d ⟩
  0# ∎)
  where r = res L u
