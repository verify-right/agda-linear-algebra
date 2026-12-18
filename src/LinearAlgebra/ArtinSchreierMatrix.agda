{-# OPTIONS --safe --without-K #-}
-- Artin–Schreier exactness in coordinates. In the basis of K over F, the
-- F-linear maps Φ − id : K → K and Tr : K → F are given by a d × d matrix D
-- and a 1 × d matrix T (`δ-matrix`, `tr-matrix`), with
--   T · D = 0                                   (`trace-after-difference`),
--   T v = 0  ⇒  D u = v for some u             (`image-exact`, explicit u),
--   D u = 0  ⇒  u = a · [1] for some a ∈ F     (`kernel-scalar`),
-- where [1] is the coordinate vector of 1 ∈ K. Rank–nullity is not used:
-- the solution comes from `ArtinSchreier.solve`.
open import Data.Nat.Base using (ℕ)
open import LinearAlgebra.EffectiveFiniteExtension using (Extension)
open import LinearAlgebra.PrimeCharacteristic using (Characteristic)
module LinearAlgebra.ArtinSchreierMatrix {q d Q : ℕ}
  (E : Extension q d Q) (C : Characteristic E) where

open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Nullary using (does)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open Extension E
open import LinearAlgebra.PrimeCharacteristic E using (K-ring)
open import LinearAlgebra.FrobeniusAdditive E C using (Φ; Φ-mul)
open import LinearAlgebra.FrobeniusTrace E C using (Tr)
open import LinearAlgebra.TraceSurjective E C using (tr; embed-tr; tr-add; tr-scale)
open import LinearAlgebra.ArtinSchreier E C using (δ; δ-add; δ-zero; δ-kernel; trace-difference; solve)
open import LinearAlgebra.FrobeniusFixedField E using (fixed-preimage)
open import LinearAlgebra.FrobeniusEmbedding E using (embedded-fixed)

private
  F-ring : CommutativeRing _ _
  F-ring = record { isCommutativeRing = field-F }
  module F = CommutativeRing F-ring
  module K = CommutativeRing K-ring
  open import Algebra.Properties.Ring (CommutativeRing.ring K-ring) using (-‿distribʳ-*)

open import Matrix.Base (CommutativeRing.semiring F-ring) using (Matrix; _·_; I; O; _≋_; sum; sum-cong-≋; delta-right)

------------------------------------------------------------------------
-- Coordinates are F-linear.

coord-add : ∀ x y i → coordinates (x +K y) i ≡ coordinates x i +F coordinates y i
coord-add x y i = trans
  (cong (λ z → coordinates z i) (trans (cong₂ _+K_ (sym (expand-coordinates x)) (sym (expand-coordinates y)))
    (sym (expand-add (coordinates x) (coordinates y)))))
  (coordinates-expand _ i)

coord-scale : ∀ a x i → coordinates (embed a *K x) i ≡ a *F coordinates x i
coord-scale a x i = trans
  (cong (λ z → coordinates z i) (trans (cong (embed a *K_) (sym (expand-coordinates x)))
    (sym (expand-scale a (coordinates x)))))
  (coordinates-expand _ i)

coord-zero : ∀ i → coordinates zeroK i ≡ zeroF
coord-zero i = trans (cong (λ z → coordinates z i) (sym zero-scale))
  (trans (coord-scale zeroF zeroK i) (F.zeroˡ _))
  where
  zero-scale : embed zeroF *K zeroK ≡ zeroK
  zero-scale = trans (cong (_*K zeroK) embed-zero) (K.zeroˡ zeroK)

------------------------------------------------------------------------
-- Finite sums in K.

sumK : ∀ {n} → (Fin n → Fin Q) → Fin Q
sumK {zero} f = zeroK
sumK {suc n} f = f Fin.zero +K sumK (λ j → f (Fin.suc j))

coord-sum : ∀ n (f : Fin n → Fin Q) i → coordinates (sumK f) i ≡ sum (λ j → coordinates (f j) i)
coord-sum zero f i = coord-zero i
coord-sum (suc n) f i = trans (coord-add _ _ i) (cong (coordinates (f Fin.zero) i +F_) (coord-sum n (λ j → f (Fin.suc j)) i))

δ-sum : ∀ n (f : Fin n → Fin Q) → δ (sumK f) ≡ sumK (λ j → δ (f j))
δ-sum zero f = δ-zero
δ-sum (suc n) f = trans (δ-add _ _) (cong (δ (f Fin.zero) +K_) (δ-sum n (λ j → f (Fin.suc j))))

tr-zero : tr zeroK ≡ zeroF
tr-zero = embed-injective (trans (embed-tr zeroK) (trans (Tr-zero′ d) (sym embed-zero)))
  where
  open import LinearAlgebra.ArtinSchreier E C using () renaming (Tr-zero to Tr-zero′)

tr-sum : ∀ n (f : Fin n → Fin Q) → tr (sumK f) ≡ sum (λ j → tr (f j))
tr-sum zero f = tr-zero
tr-sum (suc n) f = trans (tr-add _ _) (cong (tr (f Fin.zero) +F_) (tr-sum n (λ j → f (Fin.suc j))))

δ-scale : ∀ a x → δ (embed a *K x) ≡ embed a *K δ x
δ-scale a x = trans (cong₂ _+K_ (trans (Φ-mul (embed a) x) (cong (_*K Φ x) (embedded-fixed a))) (-‿distribʳ-* (embed a) x))
  (sym (K.distribˡ (embed a) (Φ x) (-K x)))

------------------------------------------------------------------------
-- Expansion in the basis.

delta-I : ∀ (j i : Fin d) → (if does (j ≟ i) then oneF else zeroF) ≡ I j i
delta-I = go
  where
  go : ∀ {n} (j i : Fin n) → (if does (j ≟ i) then oneF else zeroF) ≡ I j i
  go Fin.zero Fin.zero = refl
  go Fin.zero (Fin.suc i) = refl
  go (Fin.suc j) Fin.zero = refl
  go (Fin.suc j) (Fin.suc i) = go j i

expansion : ∀ x → x ≡ sumK (λ j → embed (coordinates x j) *K basis j)
expansion x = coordinates-injective λ i → sym
  (trans (coord-sum d _ i)
    (trans (sum-cong-≋ (λ j → trans (coord-scale _ _ i) (cong (coordinates x j *F_) (trans (basis-coordinate j i) (delta-I j i)))))
      (delta-right i (coordinates x))))

------------------------------------------------------------------------
-- The matrices.

col : (Fin d → Fin q) → Matrix d 1
col v i _ = v i

-- Column j of D holds the coordinates of Φ bⱼ − bⱼ.
D : Matrix d d
D i j = coordinates (δ (basis j)) i

-- T holds the traces of the basis vectors.
T : Matrix 1 d
T _ j = tr (basis j)

δ-matrix : ∀ x i → coordinates (δ x) i ≡ (D · col (coordinates x)) i Fin.zero
δ-matrix x i = trans (cong (λ z → coordinates (δ z) i) (expansion x))
  (trans (cong (λ z → coordinates z i) (δ-sum d _))
    (trans (coord-sum d _ i)
      (sum-cong-≋ λ j → trans (cong (λ z → coordinates z i) (δ-scale _ _))
        (trans (coord-scale (coordinates x j) (δ (basis j)) i) (F.*-comm (coordinates x j) (D i j))))))

tr-matrix : ∀ x → tr x ≡ (T · col (coordinates x)) Fin.zero Fin.zero
tr-matrix x = trans (cong tr (expansion x))
  (trans (tr-sum d _) (sum-cong-≋ λ j → trans (tr-scale (coordinates x j) (basis j)) (F.*-comm (coordinates x j) (tr (basis j)))))

tr-δ : ∀ x → tr (δ x) ≡ zeroF
tr-δ x = embed-injective (trans (embed-tr (δ x)) (trans (trace-difference x) (sym embed-zero)))

trace-after-difference : T · D ≋ O
trace-after-difference Fin.zero j = trans (sym (tr-matrix (δ (basis j)))) (tr-δ (basis j))

-- Every vector killed by T is in the image of D, with an explicit preimage.
image-exact : ∀ v → (T · col v) Fin.zero Fin.zero ≡ zeroF
  → Σ (Fin d → Fin q) λ u → ∀ i → (D · col u) i Fin.zero ≡ v i
image-exact v tv = coordinates x , λ i → trans (sym (δ-matrix x i))
  (trans (cong (λ z → coordinates z i) (proj₂ (solve y trace-zero))) (coordinates-expand v i))
  where
  y = expand v
  trace-zero : Tr d y ≡ zeroK
  trace-zero = trans (sym (embed-tr y)) (trans (cong embed
    (trans (tr-matrix y) (trans (sum-cong-≋ λ j → cong (tr (basis j) *F_) (coordinates-expand v j)) tv))) embed-zero)
  x = proj₁ (solve y trace-zero)

-- The kernel of D is the line spanned by the coordinates of 1.
kernel-scalar : ∀ u → (∀ i → (D · col u) i Fin.zero ≡ zeroF)
  → Σ (Fin q) λ a → ∀ i → u i ≡ a *F coordinates oneK i
kernel-scalar u Du = a , λ i → trans (sym (coordinates-expand u i))
  (trans (cong (λ z → coordinates z i) (trans (sym (proj₂ preimage)) (sym (K.*-identityʳ (embed a)))))
    (coord-scale a oneK i))
  where
  x = expand u
  δx : δ x ≡ zeroK
  δx = coordinates-injective λ i → trans (δ-matrix x i)
    (trans (sum-cong-≋ λ j → cong (D i j *F_) (coordinates-expand u j)) (trans (Du i) (sym (coord-zero i))))
  preimage = fixed-preimage x (δ-kernel x δx)
  a = proj₁ preimage
