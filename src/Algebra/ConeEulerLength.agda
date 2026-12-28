{-# OPTIONS --safe --without-K #-}
-- The Euler characteristic of homology lengths of a mapping cone.
--
-- Let f : C → D be a chain map. Its cone has Coneᵢ = Dᵢ ⊕ Cᵢ₋₁ and differential [d_D 0 ; f −d_C], acting on rows. With
-- C[1]ᵢ = Cᵢ₋₁ and differential −d_C, the sequence 0 → D → Cone f → C[1] → 0 is exact in each degree (`sequence`).
-- `cone-χ`: let C and D be concentrated in degrees 1, …, N, with homology of finite length. Then
--   χ (Cone f) (N+1) = χ D N − χ C N.
-- The cone lies in degrees 1, …, N+1, so its characteristic has N+1 terms. `cone-finite`: its homology has finite length.
--
-- Finite length is needed. If C = D = ℤ in degree 1 and f = p, then the cone is p : ℤ → ℤ, with characteristic 1, but
-- the torsion lengths of ℤ are 0. This cone is the middle complex of `Algebra.EulerLengthExample`.
--
-- Proof. `EulerLength.additive`, with Hᵢ₊₁(C[1]) ≅ Hᵢ(C) and H₀(C[1]) = 0.
-- Reference: C. A. Weibel, An Introduction to Homological Algebra, 1.5.1–1.5.2 (there the cone has −f in place of f).
open import Algebra.Bundles using (CommutativeRing)
import Algebra.EuclideanDomain
import Algebra.EuclideanMeasure
import Freyd.Kernel
import Algebra.UniformizerValuation
module Algebra.ConeEulerLength {c ℓ} (R : CommutativeRing c ℓ)
  (E : Algebra.EuclideanDomain.Euclidean R)
  (M : Algebra.EuclideanMeasure.Measure R E)
  (wk : Freyd.Kernel.WeakKernel R)
  (U : Algebra.UniformizerValuation.Uniformizer R)
  where

open CommutativeRing R using (semiring; ring; trans; sym; refl; -‿cong; +-identityˡ; +-identityʳ)
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _<_; s≤s)
import Data.Nat.Properties as NP
open import Data.Integer.Base as ℤ using (ℤ; +_)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
import Relation.Binary.PropositionalEquality as P
import Algebra.Properties.Ring ring as RP
open import Matrix.Base semiring
open import Matrix.BlockCat semiring using (vcat; hcat; vcat-·; ·-hcat; hcat-vcat; vcat-cong; hcat-cong; hcat-eta)
open import Matrix.RowSpanOrder R
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong)
open import Freyd.RingBridge R using (negM; ⊞-neg; zero-·)
open import Freyd.Kernel R using (colL; colR; split-product)
open import Freyd.RelativeImage R using (Through)
open Freyd.Kernel.WeakKernel wk using (ker-zero; ker-fact)
open import Algebra.HomologyLength R E M wk U
open import Algebra.ConnectingLength R E M wk U using (lower; lower-square; module Rows)
open import Algebra.EulerLength R E M wk U
open Complex

private
  neg-neg : ∀ {m n} (A : Matrix m n) → negM (negM A) ≋ A
  neg-neg A i j = RP.-‿involutive (A i j)

  neg-O : ∀ {m n} {A : Matrix m n} → A ≋ O → negM A ≋ O
  neg-O e i j = trans (-‿cong (e i j)) RP.-0#≈0#

  neg-square : ∀ {m k n} (A : Matrix m k) (B : Matrix k n) → A · B ≋ O → negM A · negM B ≋ O
  neg-square A B z = ≋-trans (negM-· A (negM B)) (neg-O (≋-trans (·-negM A B) (neg-O z)))

  ⊞-Oʳ : ∀ {m n} {A B : Matrix m n} → B ≋ O → A ⊞ B ≋ A
  ⊞-Oʳ z i j = trans (CommutativeRing.+-congˡ R (z i j)) (+-identityʳ _)

  ⊞-Oˡ : ∀ {m n} {A B : Matrix m n} → A ≋ O → A ⊞ B ≋ B
  ⊞-Oˡ z i j = trans (CommutativeRing.+-congʳ R (z i j)) (+-identityˡ _)

------------------------------------------------------------------------
-- The shift C[1]

module _ (C : Complex) where
  shift-dim : ℕ → ℕ
  shift-dim zero = 0
  shift-dim (suc i) = dim C i

  shift-d : ∀ i → Matrix (shift-dim (suc i)) (shift-dim i)
  shift-d zero = O
  shift-d (suc i) = negM (d C i)

  shift : Complex
  shift = record { dim = shift-dim ; d = shift-d ; d² = square }
    where
    square : ∀ i → shift-d (suc i) · shift-d i ≋ O
    square zero _ ()
    square (suc i) = neg-square (d C (suc i)) (d C i) (d² C i)

  private
    neg-torsion : ∀ i → Torsion (d C (suc i)) (kernel (d C i)) → Torsion (negM (d C (suc i))) (kernel (negM (d C i)))
    neg-torsion i t = proj₁ moved , proj₁ (proj₂ moved) ,
      through-trans {A = negM A} {A} {scalar (proj₁ moved) · K} (proj₁ back , proj₂ back) (proj₂ (proj₂ moved))
      where
      A = d C (suc i)
      B = d C i
      K = kernel (negM B)
      back : Through (negM A) A
      back = through-cong {A = negM A} {negM (negM A)} {A} (neg-neg A) (through-neg {A = negM A} {negM A} through-refl)
      cycles : K · B ≋ O
      cycles = ≋-trans (≋-sym (neg-neg (K · B))) (neg-O (≋-trans (≋-sym (·-negM K B)) (ker-zero (negM B))))
      moved = torsion-sub {A = A} {kernel B} {K} (ker-fact B K cycles) t

  -- Hᵢ₊₁(C[1]) and Hᵢ(C).
  shift-finite : ∀ i → FiniteLength C i → FiniteLength shift (suc i)
  shift-finite i fin = torsion-rank {A = negM (d C (suc i))} {kernel (negM (d C i))}
    (neg-torsion i (rank-torsion {A = d C (suc i)} {kernel (d C i)} fin))

  shift-length : ∀ i → FiniteLength C i → length (homology shift (suc i)) P.≡ length (homology C i)
  shift-length i fin = P.trans (homology-length (negM A) (negM B) (neg-square A B (d² C i)) (neg-torsion i t))
    (P.trans (length-span {A = negM A} {A}
        (through-cong {A = negM A} {negM (negM A)} {A} (neg-neg A) (through-neg {A = negM A} {negM A} through-refl))
        (through-neg {A = A} {A} through-refl))
      (P.sym (homology-length A B (d² C i) t)))
    where
    A = d C (suc i)
    B = d C i
    t = rank-torsion {A = A} {kernel B} fin

------------------------------------------------------------------------
-- The cone

record ChainMap (C D : Complex) : Set (c ⊔ ℓ) where
  field
    map : ∀ i → Matrix (dim C i) (dim D i)
    commutes : ∀ i → d C i · map i ≋ map (suc i) · d D i

module _ {C D : Complex} (f : ChainMap C D) where
  open ChainMap f

  cone : Complex
  cone = record
    { dim = λ i → dim D i ℕ.+ shift-dim C i
    ; d = λ i → lower (d D i) (map i) (shift-d C i)
    ; d² = λ i → lower-square (d D (suc i)) (map (suc i)) (shift-d C (suc i)) (d D i) (map i) (shift-d C i)
        (d² D i) (d² (shift C) i)
        (≋-trans (⊞-cong {A = map (suc i) · d D i} ≋-refl (≋-trans (negM-· (d C i) (map i)) (λ j k → -‿cong (commutes i j k))))
          (⊞-neg (map (suc i) · d D i)))
    }

  sequence : ShortExact D cone (shift C)
  sequence = record
    { inc = inc
    ; pro = pro
    ; inc-chain = λ i → ≋-trans (·-hcat (d D i) I O) (≋-trans (hcat-cong
        (≋-trans (·-identityʳ (d D i)) (≋-sym (≋-trans (⊞-Oʳ (zero-· (map i))) (·-identityˡ (d D i)))))
        (≋-trans (·-zeroʳ (d D i)) (≋-sym (zero-· (shift-d C i)))))
        (≋-sym (Rows.row (d D i) (map i) (shift-d C i) I O)))
    ; pro-chain = λ i → ≋-trans (vcat-· (hcat (d D i) O) (hcat (map i) (shift-d C i)) (pro i))
        (≋-trans (vcat-cong
          (≋-trans (project (d D i) O) (≋-sym (zero-· (shift-d C i))))
          (≋-trans (project (map i) (shift-d C i)) (≋-sym (·-identityˡ (shift-d C i)))))
          (≋-sym (vcat-· O I (shift-d C i))))
    ; composite = λ i → project I O
    ; injective = λ i V z → ≋-trans (≋-sym (·-identityʳ V)) (≋-trans (·-cong {A = V} ≋-refl (≋-sym (retract i)))
        (≋-trans (≋-sym (·-assoc V (inc i) (vcat I O))) (≋-trans (·-cong {B = vcat I O} z ≋-refl) (zero-· (vcat I O)))))
    ; exact = exact
    ; surjective = λ i → hcat (O {shift-dim C i} {dim D i}) I , project (O {shift-dim C i} {dim D i}) I
    }
    where
    inc : ∀ i → Matrix (dim D i) (dim D i ℕ.+ shift-dim C i)
    inc i = hcat I O
    pro : ∀ i → Matrix (dim D i ℕ.+ shift-dim C i) (shift-dim C i)
    pro i = vcat O I

    -- [X Y]·[0 ; I] = Y.
    project : ∀ {q m n} (X : Matrix q m) (Y : Matrix q n) → hcat X Y · vcat O I ≋ Y
    project X Y = ≋-trans (hcat-vcat X Y O I) (≋-trans (⊞-Oˡ (·-zeroʳ X)) (·-identityʳ Y))

    retract : ∀ i → inc i · vcat I O ≋ I
    retract i = ≋-trans (hcat-vcat I (O {dim D i} {shift-dim C i}) I (O {shift-dim C i} {dim D i}))
      (≋-trans (⊞-Oʳ {A = I · I} {O {dim D i} {shift-dim C i} · O {shift-dim C i} {dim D i}} (zero-· (O {shift-dim C i} {dim D i})))
        (·-identityˡ I))

    exact : ∀ i {q} (V : Matrix q (dim D i ℕ.+ shift-dim C i)) → V · pro i ≋ O → Through (inc i) V
    exact i V z = V₁ , ≋-trans (·-hcat V₁ I O) (≋-trans
      (hcat-cong (·-identityʳ V₁) (≋-trans (·-zeroʳ V₁) (≋-sym V₂-zero)))
      (≋-sym (hcat-eta (dim D i) (shift-dim C i) V)))
      where
      V₁ = colL {p = dim D i} {shift-dim C i} V
      V₂ = colR {p = dim D i} {shift-dim C i} V
      V₂-zero : V₂ ≋ O
      V₂-zero = ≋-trans (≋-sym (≋-trans (split-product V O I) (≋-trans (⊞-Oˡ (·-zeroʳ V₁)) (·-identityʳ V₂)))) z

------------------------------------------------------------------------
-- The characteristic of the cone

private
  -- A last term 0 does not change an alternating sum.
  alternating-last : ∀ f N → f N P.≡ 0 → alternating f (suc N) P.≡ alternating f N
  alternating-last f zero z = P.cong (λ x → + x ℤ.- + 0) z
  alternating-last f (suc N) z = P.cong (λ x → + f 0 ℤ.- x) (alternating-last (λ i → f (suc i)) N z)

module _ {C D : Complex} (f : ChainMap C D) (N : ℕ)
  (bottomC : dim C 0 P.≡ 0) (topC : dim C (suc N) P.≡ 0) (bottomD : dim D 0 P.≡ 0) (topD : dim D (suc N) P.≡ 0)
  (finC : ∀ i → i < N → FiniteLength C i) (finD : ∀ i → i < N → FiniteLength D i)
  where

  private
    finD⁺ : ∀ i → i < suc N → FiniteLength D i
    finD⁺ i (s≤s le) with NP.m≤n⇒m<n∨m≡n le
    ... | inj₁ lt = finD i lt
    ... | inj₂ P.refl = zero-finite D N topD

    fin-shift : ∀ i → i < suc N → FiniteLength (shift C) i
    fin-shift zero _ = zero-finite (shift C) 0 bottomC
    fin-shift (suc i) (s≤s lt) = shift-finite C i (finC i lt)

    shift-χ : χ (shift C) (suc N) P.≡ ℤ.- χ C N
    shift-χ = P.trans (P.cong₂ (λ x y → + x ℤ.- y) (zero-length (shift C) 0 bottomC)
        (alternating-cong N (λ i lt → shift-length C i (finC i lt))))
      (ZP.+-identityˡ (ℤ.- χ C N))

  cone-finite : ∀ i → i < suc N → FiniteLength (cone f) i
  cone-finite = finite (sequence f) (suc N) bottomD topC finD⁺ fin-shift

  cone-χ : χ (cone f) (suc N) P.≡ χ D N ℤ.- χ C N
  cone-χ = P.trans (additive (sequence f) (suc N) bottomD topC finD⁺ fin-shift)
    (P.cong₂ ℤ._+_ (alternating-last (λ i → length (homology D i)) N (zero-length D N topD)) shift-χ)
