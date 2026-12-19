{-# OPTIONS --safe --without-K #-}
-- Descent for a Frobenius cocycle: every vector is a combination of fixed traces.
--
-- Setting of `LinearAlgebra.FrobeniusDescentBasis`: A·σ(C) = C with det C ≠ 0 (matrix Hilbert 90, `fixed-basis`),
-- and a trace-dual pair b, c with Σⱼ bⱼ·Tr(cⱼ·x) = x (`LinearAlgebra.FrobeniusDescentExact.certificate`).
-- Then for every vector v and coordinate k
--   vₖ = Σⱼ bⱼ · (trow d (cⱼ·v))ₖ,                           d = f + 1,
-- i.e. v is an 𝔽_q-combination of the F_A-fixed vectors trow d (cⱼ·v) (`reconstruct-cocycle`).
-- Proof. Write v = C·u (C is invertible: adjugate). Since A·σ(C) = C, F_A(C·x) = C·σ(x), so
-- F_Aᵗ(C·u) = C·σᵗ(u) and trow d (c·v) = Σₜ σᵗ(c)·C·σᵗ(u). The scalar identity Σⱼ bⱼ Σₜ σᵗ(cⱼ·x) = x applied to the
-- entries of u gives Σⱼ bⱼ·trow d (cⱼ·v) = C·u = v.
-- Reference: J.-P. Serre, Local Fields, Ch. X §1, Prop. 3 (Galois descent for vector spaces); the case A = I is
-- `LinearAlgebra.FrobeniusDescentExact.reconstruct-vector`.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.FrobeniusDescentReconstruct {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘)
  (σ : Fin q → Fin q) (σ0 : σ 𝟘 ≡ 𝟘) (σ1 : σ 𝟙 ≡ 𝟙)
  (add : ∀ a b → σ (a ⊕ b) ≡ σ a ⊕ σ b)
  (mul : ∀ a b → σ (a ⊗ b) ≡ σ a ⊗ σ b)
  (f : ℕ) (n : ℕ) where

open import Data.Nat.Base using (zero; suc)
open import Data.Fin.Base as F using (toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Relation.Nullary.Decidable using (does; yes; no)
open import Data.Product.Base using (_,_; proj₁; proj₂; Σ; _×_)
open import Relation.Binary.PropositionalEquality using (refl; cong; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Field; Row; Matrix; dot; dot-cong; _≐_; dot-scale)
open CommutativeRing Field using (_+_; _*_; 0#; 1#; zeroˡ; zeroʳ; *-identityˡ; *-identityʳ; *-comm; *-assoc) renaming (Carrier to K)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-sym; dot-row)
open import LinearAlgebra.EncodeLinear isField _≟_ inverse using (dot-dot)
open import Matrix.Determinant Field using (det)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (sum; sum-cong-≋)
import Matrix.Adjugate Field as Adj
open import Matrix.Base (CommutativeRing.semiring Field) using (_·_)
import LinearAlgebra.CyclicTrace isField σ σ0 σ1 add mul as C
open import LinearAlgebra.FrobeniusDescentCocycle isField inverse nontrivial σ σ0 σ1 add mul f n
  using (applyA; applyA-cong; iterateF; iterateF-cong; iterateF-scale; σpow; trow)
open import LinearAlgebra.FrobeniusDescentSpan isField inverse nontrivial σ σ0 σ1 add mul f n using (trace-dot; agree)

-- A nonsingular matrix has a right preimage for every vector: C·u = v.
preimage : (Cm : Matrix n n) → det Cm ≢ 0# → ∀ (v : Row n) → ∃ λ u → ∀ i → dot (Cm i) u ≡ v i
preimage Cm nz v with inverse (det Cm) nz
... | y , dy = (λ l → y * dot (Adj.adj Cm l) v) , λ i → trans (dot-scaleʳ′ y (Cm i) (λ l → dot (Adj.adj Cm l) v))
  (trans (cong (y *_) (trans (dot-dot (Cm i) (Adj.adj Cm) v) (dot-cong′ (λ k → adj-entry i k))))
    (trans (cong (y *_) (trans (dot-scale (det Cm) (Id n i) v) (cong (det Cm *_) (dot-row i v))))
      (trans (sym (*-assoc y (det Cm) (v i))) (trans (cong (_* v i) (trans (*-comm y (det Cm)) dy)) (*-identityˡ _)))))
  where
  dot-scaleʳ′ : ∀ c (u x : Row n) → dot u (λ i → c * x i) ≡ c * dot u x
  dot-scaleʳ′ c u x = trans (dot-sym u _) (trans (dot-scale c x u) (cong (c *_) (dot-sym x u)))
  adj-entry : ∀ i k → dot (Cm i) (λ l → Adj.adj Cm l k) ≡ det Cm * Id n i k
  adj-entry i k with i ≟ k
  ... | yes refl = trans (Adj.adjugate-diagonal Cm i) (sym (*-identityʳ _))
  ... | no ne = trans (Adj.adjugate-off Cm i k ne) (sym (zeroʳ _))
  dot-cong′ : ∀ {r s : Row n} → (∀ k → r k ≡ s k) → dot r v ≡ dot s v
  dot-cong′ e = sum-cong-≋ {n} (λ k → cong (_* v k) (e k))

private
  σ-dot : ∀ {m} (r x : Row m) → σ (dot r x) ≡ dot (λ j → σ (r j)) (λ j → σ (x j))
  σ-dot {zero} r x = σ0
  σ-dot {suc m} r x = trans (add _ _) (cong₂ _+_ (mul _ _) (σ-dot (λ j → r (F.suc j)) (λ j → x (F.suc j))))
    where open import Relation.Binary.PropositionalEquality using (cong₂)

  -- Σ_t r·g_t = r·Σ_t g_t.
  dot-sum : ∀ {N m} (r : Row m) (g : Fin N → Row m) →
    sum {N} (λ t → dot r (g t)) ≡ dot r (λ k → sum {N} (λ t → g t k))
  dot-sum {N} {m} r g = trans (∑-comm {N} {m} (λ t k → r k * g t k))
    (sum-cong-≋ {m} (λ k → sym (*-distribˡ-sum {N} (r k) (λ t → g t k))))
    where open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field) using (∑-comm)
          open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring Field) using (*-distribˡ-sum)

module _ (A : Matrix n n) (Cm : Matrix n n) (fixedC : ∀ m k → applyA A (λ l → Cm l m) k ≡ Cm k m) where
  private
    dotˡ : ∀ {r s x : Row n} → (∀ k → r k ≡ s k) → dot r x ≡ dot s x
    dotˡ {x = x} e = sum-cong-≋ {n} (λ k → cong (_* x k) (e k))

  -- F_A(C·u) = C·σ(u).
  apply-C : ∀ (u : Row n) k → applyA A (λ l → dot (Cm l) u) k ≡ dot (Cm k) (λ m → σ (u m))
  apply-C u k = trans (dot-cong (A k) (λ l → σ-dot (Cm l) u))
    (trans (dot-dot (A k) (λ l m → σ (Cm l m)) (λ m → σ (u m)))
      (trans (dotˡ (λ m → fixedC m k)) refl))

  -- F_Aᵗ(C·u) = C·σᵗ(u).
  iterate-C : ∀ t (u : Row n) k → iterateF A t (λ l → dot (Cm l) u) k ≡ dot (Cm k) (λ m → C.pow t (u m))
  iterate-C zero u k = refl
  iterate-C (suc t) u k = trans (applyA-cong A (λ l → iterate-C t u l) k) (apply-C (λ m → C.pow t (u m)) k)

  trow-pt : ∀ w k → trow A (suc f) w k ≡ sum {suc f} (λ t → iterateF A (toℕ t) w k)
  trow-pt w k = trans (sym (dot-row k (trow A (suc f) w)))
    (trans (trace-dot A (suc f) w (Id n k)) (sum-cong-≋ {suc f} (λ t → dot-row k (iterateF A (toℕ t) w))))

  private
    dscale : ∀ c (r y : Row n) → c * dot r y ≡ dot r (λ i → c * y i)
    dscale c r y = sym (trans (dot-sym r _) (trans (dot-scale c y r) (cong (c *_) (dot-sym y r))))

  module _ {m : ℕ} (b c : Fin m → K)
    (dual : ∀ x → dot b (λ j → sum {suc f} (λ t → C.pow (toℕ t) (c j * x))) ≡ x) where

    -- Row k of F_A-fixed traces of c_j·(C u).
    trace-C : ∀ (u : Row n) j k → trow A (suc f) (λ i → c j * dot (Cm i) u) k ≡
      dot (Cm k) (λ m′ → sum {suc f} (λ t → C.pow (toℕ t) (c j * u m′)))
    trace-C u j k = trans (trow-pt (λ i → c j * dot (Cm i) u) k)
      (trans (sum-cong-≋ {suc f} term) (dot-sum {suc f} {n} (Cm k) (λ t m′ → C.pow (toℕ t) (c j * u m′))))
      where
      term : ∀ t → iterateF A (toℕ t) (λ i → c j * dot (Cm i) u) k ≡ dot (Cm k) (λ m′ → C.pow (toℕ t) (c j * u m′))
      term t = trans (iterateF-scale A (toℕ t) (c j) (λ l → dot (Cm l) u) k)
        (trans (cong (σpow A (toℕ t) (c j) *_) (iterate-C (toℕ t) u k))
          (trans (dscale (σpow A (toℕ t) (c j)) (Cm k) (λ m′ → C.pow (toℕ t) (u m′)))
            (dot-cong (Cm k) (λ m′ → trans (cong (_* C.pow (toℕ t) (u m′)) (agree A (toℕ t) (c j)))
              (sym (C.pow-product (toℕ t) (c j) (u m′)))))))

    reconstruct-C : ∀ (u : Row n) k → dot (Cm k) u ≡ dot b (λ j → trow A (suc f) (λ i → c j * dot (Cm i) u) k)
    reconstruct-C u k = sym (trans (dot-cong b (λ j → trace-C u j k))
      (trans (dot-cong b (λ j → dot-sym (Cm k) (S j)))
        (trans (dot-dot b S (Cm k))
          (trans (dotˡ (λ m′ → dual (u m′))) (dot-sym u (Cm k))))))
      where
      S : Fin m → Row n
      S j m′ = sum {suc f} (λ t → C.pow (toℕ t) (c j * u m′))

    -- Descent: every vector is a combination of the fixed traces trow d (cⱼ·v).
    reconstruct-cocycle : det Cm ≢ 0# → ∀ (v : Row n) k → v k ≡ dot b (λ j → trow A (suc f) (λ i → c j * v i) k)
    reconstruct-cocycle nz v k with preimage Cm nz v
    ... | u , Cu≡v = trans (sym (Cu≡v k)) (trans (reconstruct-C u k)
      (dot-cong b (λ j → trow-cong j)))
      where
      trow-cong : ∀ j → trow A (suc f) (λ i → c j * dot (Cm i) u) k ≡ trow A (suc f) (λ i → c j * v i) k
      trow-cong j = trans (trow-pt _ k) (trans (sum-cong-≋ {suc f} (λ t → iterateF-cong A (toℕ t) (λ i → cong (c j *_) (Cu≡v i)) k))
        (sym (trow-pt _ k)))
