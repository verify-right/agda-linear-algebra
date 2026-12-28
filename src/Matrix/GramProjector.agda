{-# OPTIONS --safe --without-K #-}
-- BC-7: the Gram adjugate projector over a commutative ring.
--
-- For B : n × r, G = BᵀB (r × r), d = det G and Q = B · adj G · Bᵀ (n × n):
--   gram-adj      : G · adj G ≋ d ⋆ I          (adjugate identity for G)
--   Q-quadratic   : Q · Q ≋ d ⋆ Q              (Q is d times an idempotent)
-- No division is used; d is not assumed invertible. Over a field with d ≠ 0,
-- Q/d is the orthogonal projector onto the column space of B.
-- BC-8: under the hypothesis that d is cancellable (`Cancel d`; it holds when
--   d > 0 in an ordered integral domain, e.g. ℤ or ℚ):
--   left-adjugate : adj A · A ≋ det A ⋆ I     (from det Aᵀ = det A)
--   projector-sym : Qᵀ ≋ Q,   projector-B : Q · B ≋ d ⋆ B.
-- Unconditionally: A · B ≋ O → A · Q ≋ O (`projector-kernel`).
-- Not proved here: d ≥ 0 (sum of squared minors, Matrix.GramDeterminant.gram)
--   and rank Q = nullity A.
-- Reference: R. A. Horn, C. R. Johnson, Matrix Analysis, 2nd ed., CUP 2013,
--   §0.8.2 (adjugate identity) and §7.3 (orthogonal projector B(BᵀB)⁻¹Bᵀ).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.GramProjector {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable using (yes; no)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Matrix.Base semiring
open import Matrix.Determinant R using (det)
open import Matrix.Determinant.Transpose R using (det-transpose)
open import Matrix.Adjugate R using (adj; adjugate-diagonal; adjugate-off)

private
  variable m k n r : ℕ

------------------------------------------------------------------------
-- Scalar multiplication.

infixr 7 _⋆_
_⋆_ : Carrier → Matrix m n → Matrix m n
(s ⋆ A) i j = s * A i j

⋆-cong : ∀ {s s′} {A A′ : Matrix m n} → s ≈ s′ → A ≋ A′ → s ⋆ A ≋ s′ ⋆ A′
⋆-cong e f i j = *-cong e (f i j)

·-⋆ˡ : (s : Carrier) (A : Matrix m k) (B : Matrix k n) → A · (s ⋆ B) ≋ s ⋆ (A · B)
·-⋆ˡ {k = k} s A B i j = trans (sum-cong-≋ {k} (λ l → lemma (A i l) s (B l j)))
  (sym (*-distribˡ-sum {k} s (λ l → A i l * B l j)))
  where
  lemma : ∀ a s b → a * (s * b) ≈ s * (a * b)
  lemma a s b = trans (sym (*-assoc a s b)) (trans (*-congʳ (*-comm a s)) (*-assoc s a b))

·-⋆ʳ : (s : Carrier) (A : Matrix m k) (B : Matrix k n) → (s ⋆ A) · B ≋ s ⋆ (A · B)
·-⋆ʳ {k = k} s A B i j = trans (sum-cong-≋ {k} (λ l → *-assoc s (A i l) (B l j)))
  (sym (*-distribˡ-sum {k} s (λ l → A i l * B l j)))

-- The scalar matrix s ⋆ I acts as multiplication by s.
scalar-left : (s : Carrier) (A : Matrix m n) → (s ⋆ I) · A ≋ s ⋆ A
scalar-left s A = ≋-trans (·-⋆ʳ s I A) (⋆-cong refl (·-identityˡ A))

------------------------------------------------------------------------
-- The Gram matrix, its determinant and the projector.

gram : Matrix n r → Matrix r r
gram B = (B ᵀ) · B

gram-det : Matrix n r → Carrier
gram-det B = det (gram B)

projector : Matrix n r → Matrix n n
projector B = (B · adj (gram B)) · (B ᵀ)

-- G · adj G = (det G) ⋆ I, from the diagonal and off-diagonal adjugate identities.
adjugate-identity : (A : Matrix r r) → A · adj A ≋ det A ⋆ I
adjugate-identity A i j with i ≟ j
... | yes P.refl = trans (adjugate-diagonal A i) (sym (trans (*-congˡ (reflexive (I-diag i))) (*-identityʳ _)))
  where
  I-diag : ∀ {n} (i : Fin n) → I i i P.≡ 1#
  I-diag Fin.zero = P.refl
  I-diag (Fin.suc i) = I-diag i
... | no i≢j = trans (adjugate-off A i j i≢j) (sym (trans (*-congˡ (reflexive (I-off i≢j))) (zeroʳ _)))
  where
  I-off : ∀ {n} {i j : Fin n} → i P.≢ j → I i j P.≡ 0#
  I-off {i = Fin.zero} {Fin.zero} ne = ⊥-elim (ne P.refl)
  I-off {i = Fin.zero} {Fin.suc j} ne = P.refl
  I-off {i = Fin.suc i} {Fin.zero} ne = P.refl
  I-off {i = Fin.suc i} {Fin.suc j} ne = I-off (λ e → ne (P.cong Fin.suc e))

gram-adj : (B : Matrix n r) → gram B · adj (gram B) ≋ gram-det B ⋆ I
gram-adj B = adjugate-identity (gram B)

-- Q² = d Q.
projector-quadratic : (B : Matrix n r) → projector B · projector B ≋ gram-det B ⋆ projector B
projector-quadratic {n} {r} B = ≋-trans (·-assoc P Bᵀ (P · Bᵀ)) (≋-trans (·-cong {A = P} ≋-refl step) (·-⋆ˡ d P Bᵀ))
  where
  d = gram-det B
  Bᵀ = B ᵀ
  P = B · adj (gram B)
  -- Bᵀ · (P · Bᵀ) = d ⋆ Bᵀ
  step : Bᵀ · (P · Bᵀ) ≋ d ⋆ Bᵀ
  step = ≋-trans (≋-sym (·-assoc Bᵀ P Bᵀ)) (≋-trans (·-cong {B = Bᵀ} (≋-sym (·-assoc Bᵀ B (adj (gram B)))) ≋-refl)
         (≋-trans (·-cong {B = Bᵀ} (gram-adj B) ≋-refl) (scalar-left d Bᵀ)))

------------------------------------------------------------------------
-- BC-8: left adjugate identity, symmetry and range of the projector.

Cancel : Carrier → Set (c ⊔ ℓ)
Cancel d = ∀ {x y} → d * x ≈ d * y → x ≈ y

⋆-cancel : ∀ {d} → Cancel d → ∀ {A A′ : Matrix m n} → d ⋆ A ≋ d ⋆ A′ → A ≋ A′
⋆-cancel can e i j = can (e i j)

ᵀ-· : (A : Matrix m k) (B : Matrix k n) → (A · B) ᵀ ≋ (B ᵀ) · (A ᵀ)
ᵀ-· {k = k} A B i j = sum-cong-≋ {k} (λ l → *-comm (A j l) (B l i))

⋆-ᵀ : (s : Carrier) (A : Matrix m n) → (s ⋆ A) ᵀ ≋ s ⋆ (A ᵀ)
⋆-ᵀ s A i j = refl

I-sym : ∀ {n} (i j : Fin n) → I i j P.≡ I j i
I-sym Fin.zero Fin.zero = P.refl
I-sym Fin.zero (Fin.suc j) = P.refl
I-sym (Fin.suc i) Fin.zero = P.refl
I-sym (Fin.suc i) (Fin.suc j) = I-sym i j

⋆I-ᵀ : (s : Carrier) → (s ⋆ I {r}) ᵀ ≋ s ⋆ I
⋆I-ᵀ s i j = *-congˡ (reflexive (I-sym j i))

·-zeroˡ : (A : Matrix k n) → O {m} {k} · A ≋ O
·-zeroˡ {k = k} A i j = trans (sum-cong-≋ {k} (λ l → zeroˡ (A l j))) (sum-zero k)

-- adj A · A = det A ⋆ I: apply the right identity to Aᵀ, transpose, and
-- identify (adj Aᵀ)ᵀ with adj A by cancelling det A.
left-adjugate : (A : Matrix r r) → Cancel (det A) → adj A · A ≋ det A ⋆ I
left-adjugate {r} A can = ≋-trans (·-cong {A = adj A} {B = A} (≋-sym W≡X) ≋-refl) WA
  where
  d = det A
  X = adj A
  W = (adj (A ᵀ)) ᵀ
  det-ᵀ : det (A ᵀ) ≈ d
  det-ᵀ = det-transpose A
  WA : W · A ≋ d ⋆ I
  WA = ≋-trans (≋-sym (ᵀ-· A′ (adj A′)) ) (≋-trans (ᵀ-cong (adjugate-identity A′))
       (≋-trans (⋆I-ᵀ (det A′)) (⋆-cong det-ᵀ ≋-refl)))
    where
    A′ = A ᵀ
    ᵀ-cong : ∀ {M N : Matrix r r} → M ≋ N → M ᵀ ≋ N ᵀ
    ᵀ-cong e i j = e j i
  W≡X : W ≋ X
  W≡X = ⋆-cancel can (≋-trans (⋆-cong refl (≋-sym (·-identityʳ W)))
        (≋-trans (≋-sym (·-⋆ˡ d W I))
        (≋-trans (·-cong {A = W} ≋-refl (≋-sym (adjugate-identity A)))
        (≋-trans (≋-sym (·-assoc W A X))
        (≋-trans (·-cong {B = X} WA ≋-refl) (scalar-left d X))))))

-- Qᵀ = Q, Q·B = d B and A·B = 0 ⇒ A·Q = 0, for B : n × r with d = det BᵀB.
gram-sym : (B : Matrix n r) → gram B ᵀ ≋ gram B
gram-sym B = ᵀ-· (B ᵀ) B

adj-gram-sym : (B : Matrix n r) → Cancel (gram-det B) → (adj (gram B)) ᵀ ≋ adj (gram B)
adj-gram-sym B can = ≋-sym (⋆-cancel can (≋-trans (⋆-cong refl (≋-sym (·-identityʳ X)))
  (≋-trans (≋-sym (·-⋆ˡ d X I))
  (≋-trans (·-cong {A = X} ≋-refl (≋-sym GXᵀ))
  (≋-trans (≋-sym (·-assoc X G Xᵀ))
  (≋-trans (·-cong {B = Xᵀ} (left-adjugate G can) ≋-refl) (scalar-left d Xᵀ)))))))
  where
  G = gram B
  d = gram-det B
  X = adj G
  Xᵀ = X ᵀ
  -- G · Xᵀ = d I: transpose X · G = d I, using Gᵀ = G.
  GXᵀ : G · Xᵀ ≋ d ⋆ I
  GXᵀ = ≋-trans (·-cong {B = Xᵀ} (≋-sym (gram-sym B)) ≋-refl)
        (≋-trans (≋-sym (ᵀ-· X G)) (≋-trans (λ i j → left-adjugate G can j i) (⋆I-ᵀ d)))

projector-sym : (B : Matrix n r) → Cancel (gram-det B) → projector B ᵀ ≋ projector B
projector-sym B can = ≋-trans (ᵀ-· (B · X) (B ᵀ))
  (≋-trans (·-cong {A = B} ≋-refl (ᵀ-· B X))
  (≋-trans (·-cong {A = B} ≋-refl (·-cong {B = B ᵀ} (adj-gram-sym B can) ≋-refl))
  (≋-sym (·-assoc B X (B ᵀ)))))
  where X = adj (gram B)

projector-B : (B : Matrix n r) → Cancel (gram-det B) → projector B · B ≋ gram-det B ⋆ B
projector-B B can = ≋-trans (·-assoc (B · X) (B ᵀ) B)
  (≋-trans (·-assoc B X (gram B))
  (≋-trans (·-cong {A = B} ≋-refl (left-adjugate (gram B) can))
  (≋-trans (·-⋆ˡ (gram-det B) B I) (⋆-cong refl (·-identityʳ B)))))
  where X = adj (gram B)

projector-kernel : (A : Matrix m n) (B : Matrix n r) → A · B ≋ O → A · projector B ≋ O
projector-kernel A B AB = ≋-trans (≋-sym (·-assoc A (B · X) (B ᵀ)))
  (≋-trans (·-cong {B = B ᵀ} (≋-sym (·-assoc A B X)) ≋-refl)
  (≋-trans (·-cong {B = B ᵀ} (·-cong {B = X} AB ≋-refl) ≋-refl)
  (≋-trans (·-cong {B = B ᵀ} (·-zeroˡ X) ≋-refl) (·-zeroˡ (B ᵀ)))))
  where X = adj (gram B)
