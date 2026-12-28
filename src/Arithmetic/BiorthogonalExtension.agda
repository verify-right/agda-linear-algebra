{-# OPTIONS --safe --without-K #-}
-- Biorthogonal systems and their extension by one functional (the Schur step of column flushing).
--
-- Setting: K a commutative ring (a field where `inv` is used), V a K-module, q₁,…,q_t linear functionals V → K.
-- A *biorthogonal system* is a list of pairs (qₛ, wₛ), wₛ ∈ V, with qₛ(wₛ′) = δₛₛ′. It is the explicit inverse of the
-- matrix G = (qₛ(u_t′)): if the wₛ are combinations of u₁,…,u_t, then G·H = I for the coefficient matrix H of the wₛ.
--
-- Extension (`extend`). Given a system for q₁,…,q_{t-1}, a new functional q and a vector u, put
--   u′ = u − Σₛ qₛ(u) wₛ ,   w = u′ / q(u′) ,   wₛ ↦ wₛ − q(wₛ) w .
-- If q(u′) ≠ 0, the result is a biorthogonal system for q, q₁,…,q_{t-1}. The condition q(u′) ≠ 0 is
-- ℓ(u) ≠ 0 for the functional ℓ = q − Σₛ q(wₛ) qₛ, which is affine in u: this is the Schur complement
-- σ = q(u_t) − (row)·G⁻¹·(column) of the block matrix [[G, ·], [·, q(u_t)]], read off without matrix algebra.
-- Reference: Schur complement and block inversion, e.g. Horn–Johnson, Matrix Analysis, 2nd ed., §0.7.3 (statement
-- recalled, not re-verified here); this module proves the biorthogonal form directly.
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Module.Bundles using (LeftModule)
open import Level using (_⊔_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.BiorthogonalExtension {c ℓ m ℓm} (R : CommutativeRing c ℓ)
  (V : LeftModule (CommutativeRing.ring R) m ℓm)
  (let module K = CommutativeRing R)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open CommutativeRing R renaming (setoid to Ksetoid)
open LeftModule V renaming (Carrierᴹ to Vec)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
import Relation.Binary.Reasoning.Setoid Ksetoid as KR
import Relation.Binary.Reasoning.Setoid ≈ᴹ-setoid as VR

-- Linear functionals.
record Lin (q : Vec → Carrier) : Set (c ⊔ ℓ ⊔ m ⊔ ℓm) where
  field
    q-cong : ∀ {x y} → x ≈ᴹ y → q x ≈ q y
    q-add : ∀ x y → q (x +ᴹ y) ≈ q x + q y
    q-smul : ∀ a x → q (a *ₗ x) ≈ a * q x

Fun = Vec → Carrier
Pair = Fun × Vec

-- Σ qₛ(u)·wₛ.
proj : List Pair → Vec → Vec
proj [] u = 0ᴹ
proj ((q , w) ∷ L) u = q u *ₗ w +ᴹ proj L u

-- Residual u − proj u, written with the scalar −1.
res : List Pair → Vec → Vec
res L u = u +ᴹ (- 1# *ₗ proj L u)

-- Biorthogonal systems.
data Bio : List Pair → Set (c ⊔ ℓ ⊔ m ⊔ ℓm) where
  nil : Bio []
  cons : ∀ {q w L} → Bio L → q w ≈ 1# →
         All (λ p → q (proj₂ p) ≈ 0# × proj₁ p w ≈ 0#) L → Bio ((q , w) ∷ L)

-- All functionals of a list are linear.
LinAll : List Pair → Set (c ⊔ ℓ ⊔ m ⊔ ℓm)
LinAll = All (λ p → Lin (proj₁ p))

module _ {q : Fun} (lq : Lin q) where
  open Lin lq

  q-0 : q 0ᴹ ≈ 0#
  q-0 = let open KR in begin
    q 0ᴹ ≈⟨ q-cong (≈ᴹ-sym (*ₗ-zeroʳ 0#)) ⟩
    q (0# *ₗ 0ᴹ) ≈⟨ q-smul 0# 0ᴹ ⟩
    0# * q 0ᴹ ≈⟨ zeroˡ _ ⟩
    0# ∎

  -- q annihilates proj L u when it annihilates every wₛ.
  ann-proj : ∀ L u → All (λ p → q (proj₂ p) ≈ 0#) L → q (proj L u) ≈ 0#
  ann-proj [] u [] = q-0
  ann-proj ((q′ , w) ∷ L) u (z ∷ zs) = let open KR in begin
    q (q′ u *ₗ w +ᴹ proj L u) ≈⟨ q-add _ _ ⟩
    q (q′ u *ₗ w) + q (proj L u) ≈⟨ +-cong (q-smul _ _) (ann-proj L u zs) ⟩
    q′ u * q w + 0# ≈⟨ +-cong (*-congˡ z) refl ⟩
    q′ u * 0# + 0# ≈⟨ +-cong (zeroʳ _) refl ⟩
    0# + 0# ≈⟨ +-identityˡ 0# ⟩
    0# ∎

  q-comb : ∀ x a y → q (x +ᴹ a *ₗ y) ≈ q x + a * q y
  q-comb x a y = let open KR in begin
    q (x +ᴹ a *ₗ y) ≈⟨ q-add _ _ ⟩
    q x + q (a *ₗ y) ≈⟨ +-congˡ (q-smul a y) ⟩
    q x + a * q y ∎

shift : ∀ {L} a w P u → LinAll L → All (λ p → proj₁ p w ≈ 0#) L → All (λ p → proj₁ p P ≈ proj₁ p u) L →
        All (λ p → proj₁ p (a *ₗ w +ᴹ P) ≈ proj₁ p u) L
shift a w P u [] [] [] = []
shift {(q′ , _) ∷ _} a w P u (l ∷ ls) (z ∷ zs) (e ∷ es) = step ∷ shift a w P u ls zs es
  where
    step : q′ (a *ₗ w +ᴹ P) ≈ q′ u
    step = let open KR; open Lin l in begin
      q′ (a *ₗ w +ᴹ P) ≈⟨ q-add _ _ ⟩
      q′ (a *ₗ w) + q′ P ≈⟨ +-cong (q-smul _ _) e ⟩
      a * q′ w + q′ u ≈⟨ +-cong (*-congˡ z) refl ⟩
      a * 0# + q′ u ≈⟨ +-cong (zeroʳ a) refl ⟩
      0# + q′ u ≈⟨ +-identityˡ _ ⟩
      q′ u ∎

-- Each functional of a system returns its own value on proj: qₛ(proj L u) = qₛ(u).
proj-eval : ∀ {L} → Bio L → LinAll L → ∀ u → All (λ p → proj₁ p (proj L u) ≈ proj₁ p u) L
proj-eval nil [] u = []
proj-eval {(q , w) ∷ L} (cons b qw cross) (lq ∷ ls) u =
  head ∷ shift (q u) w (proj L u) u ls (All.map proj₂ cross) (proj-eval b ls u)
  where
    open Lin lq
    head : q (q u *ₗ w +ᴹ proj L u) ≈ q u
    head = let open KR in begin
      q (q u *ₗ w +ᴹ proj L u) ≈⟨ q-add _ _ ⟩
      q (q u *ₗ w) + q (proj L u) ≈⟨ +-cong (q-smul _ _) (ann-proj lq L u (All.map proj₁ cross)) ⟩
      q u * q w + 0# ≈⟨ +-cong (*-congˡ qw) refl ⟩
      q u * 1# + 0# ≈⟨ +-identityʳ _ ⟩
      q u * 1# ≈⟨ *-identityʳ _ ⟩
      q u ∎

-- Update wₛ ↦ wₛ − q(wₛ)·w.
upd : Fun → Vec → List Pair → List Pair
upd q w [] = []
upd q w ((q′ , w′) ∷ L) = (q′ , w′ +ᴹ (- q w′) *ₗ w) ∷ upd q w L

module _ {q : Fun} (lq : Lin q) {w : Vec} (qw : q w ≈ 1#) where

  private
    comb-zero : ∀ {q′} → Lin q′ → ∀ x a → q′ x ≈ 0# → q′ w ≈ 0# → q′ (x +ᴹ a *ₗ w) ≈ 0#
    comb-zero {q′} l x a hx hy = let open KR in begin
      q′ (x +ᴹ a *ₗ w) ≈⟨ q-comb l x a w ⟩
      q′ x + a * q′ w ≈⟨ +-cong hx (*-congˡ hy) ⟩
      0# + a * 0# ≈⟨ +-cong refl (zeroʳ a) ⟩
      0# + 0# ≈⟨ +-identityˡ 0# ⟩
      0# ∎

  -- The new pair (q, w) against the updated list.
  head-cross : ∀ L → All (λ p → proj₁ p w ≈ 0#) L →
               All (λ p → q (proj₂ p) ≈ 0# × proj₁ p w ≈ 0#) (upd q w L)
  head-cross [] [] = []
  head-cross ((q″ , w″) ∷ L) (z ∷ zs) = (first , z) ∷ head-cross L zs
    where
      first : q (w″ +ᴹ (- q w″) *ₗ w) ≈ 0#
      first = let open KR in begin
        q (w″ +ᴹ (- q w″) *ₗ w) ≈⟨ q-comb lq w″ (- q w″) w ⟩
        q w″ + (- q w″) * q w ≈⟨ +-cong refl (*-congˡ qw) ⟩
        q w″ + (- q w″) * 1# ≈⟨ +-cong refl (*-identityʳ _) ⟩
        q w″ + - q w″ ≈⟨ -‿inverseʳ _ ⟩
        0# ∎

  -- An updated pair (q′, w′ − q(w′)w) against the updated list.
  cross-upd : ∀ {q′ w′} → Lin q′ → q′ w ≈ 0# → ∀ L → LinAll L → All (λ p → proj₁ p w ≈ 0#) L →
              All (λ p → q′ (proj₂ p) ≈ 0# × proj₁ p w′ ≈ 0#) L →
              All (λ p → q′ (proj₂ p) ≈ 0# × proj₁ p (w′ +ᴹ (- q w′) *ₗ w) ≈ 0#) (upd q w L)
  cross-upd l′ z′ [] [] [] [] = []
  cross-upd {q′} {w′} l′ z′ ((q″ , w″) ∷ L) (l″ ∷ ls) (z″ ∷ zs) ((a , b) ∷ cs) =
    (comb-zero l′ w″ (- q w″) a z′ , comb-zero l″ w′ (- q w′) b z″) ∷ cross-upd l′ z′ L ls zs cs

  upd-bio : ∀ {L} → Bio L → LinAll L → All (λ p → proj₁ p w ≈ 0#) L → Bio (upd q w L)
  upd-bio nil [] [] = nil
  upd-bio {(q′ , w′) ∷ L} (cons b q′w′ cross) (l′ ∷ ls) (z′ ∷ zs) =
    cons (upd-bio b ls zs) diag (cross-upd l′ z′ L ls zs cross)
    where
      diag : q′ (w′ +ᴹ (- q w′) *ₗ w) ≈ 1#
      diag = let open KR in begin
        q′ (w′ +ᴹ (- q w′) *ₗ w) ≈⟨ q-comb l′ w′ (- q w′) w ⟩
        q′ w′ + (- q w′) * q′ w ≈⟨ +-cong q′w′ (*-congˡ z′) ⟩
        1# + (- q w′) * 0# ≈⟨ +-cong refl (zeroʳ _) ⟩
        1# + 0# ≈⟨ +-identityʳ 1# ⟩
        1# ∎

-- The residual u − P is annihilated by every functional that takes the same value on P and u.
res-zero : ∀ {L} P u → LinAll L → All (λ p → proj₁ p P ≈ proj₁ p u) L →
           All (λ p → proj₁ p (u +ᴹ (- 1#) *ₗ P) ≈ 0#) L
res-zero P u [] [] = []
res-zero {(q , _) ∷ _} P u (l ∷ ls) (e ∷ es) = step ∷ res-zero P u ls es
  where
    step : q (u +ᴹ (- 1#) *ₗ P) ≈ 0#
    step = let open KR in begin
      q (u +ᴹ (- 1#) *ₗ P) ≈⟨ q-comb l u (- 1#) P ⟩
      q u + (- 1#) * q P ≈⟨ +-cong refl (*-congˡ e) ⟩
      q u + (- 1#) * q u ≈⟨ +-cong (sym (*-identityˡ _)) refl ⟩
      1# * q u + (- 1#) * q u ≈⟨ sym (distribʳ (q u) 1# (- 1#)) ⟩
      (1# + - 1#) * q u ≈⟨ *-congʳ (-‿inverseʳ 1#) ⟩
      0# * q u ≈⟨ zeroˡ _ ⟩
      0# ∎

-- Schur step. If q(res L u) = c ≠ 0 and c·d = 1, the system extends by (q, w) with w = d·res L u.
extend : ∀ {q L} → Lin q → Bio L → LinAll L → ∀ u d → q (res L u) * d ≈ 1# →
         Bio ((q , d *ₗ res L u) ∷ upd q (d *ₗ res L u) L)
extend {q} {L} lq b ls u d cd =
  cons (upd-bio lq qw b ls zero-all) qw (head-cross lq qw L zero-all)
  where
    open Lin lq
    r = res L u
    qw : q (d *ₗ r) ≈ 1#
    qw = trans (q-smul d r) (trans (*-comm d (q r)) cd)
    zero-all : All (λ p → proj₁ p (d *ₗ r) ≈ 0#) L
    zero-all = scale-zero ls (res-zero (proj L u) u ls (proj-eval b ls u))
      where
        scale-zero : ∀ {L′} → LinAll L′ → All (λ p → proj₁ p r ≈ 0#) L′ → All (λ p → proj₁ p (d *ₗ r) ≈ 0#) L′
        scale-zero [] [] = []
        scale-zero {(q′ , _) ∷ _} (l′ ∷ ls′) (z ∷ zs) =
          trans (Lin.q-smul l′ d r) (trans (*-congˡ z) (zeroʳ d)) ∷ scale-zero ls′ zs
