{-# OPTIONS --safe --without-K #-}
-- A nonzero minor selects distinct rows and distinct columns.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.MinorSelection {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Fin.Base using (Fin; _<_)
open import Data.Fin.Properties using (_≟_; <-cmp)
open import Data.Vec.Base using (tabulate)
open import Data.Vec.Properties using (lookup∘tabulate; tabulate-∘)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Nullary using (yes; no; ¬_)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Algebra.Alternating R using (alt-map)
open import Matrix.Base semiring using (Matrix)
open import Matrix.Determinant R using (det; det-cong; D; D-alternating)
open import Matrix.Determinant.Sign R using (square-alternating)
open import Matrix.Determinant.Transpose R using (ε-repeat; det-transpose)

private
  repeated : ∀ {r} (M : Matrix r r) {i j} → i < j →
    (∀ k → M i k ≈ M j k) → det M ≈ 0#
  repeated {r} M {i} {j} lt eq = trans (det-cong {M = M} {N = λ a → M (σ a)} same)
    (trans (reflexive (P.cong (D {m = r}) (tabulate-∘ M σ)))
      (trans (square-alternating (alt-map M (D-alternating r)) (tabulate σ))
        (trans (*-congʳ (ε-repeat (tabulate σ) lt hit)) (zeroˡ _))))
    where
    σ : Fin r → Fin r
    σ a with a ≟ i
    ... | yes _ = j
    ... | no _ = a

    same : ∀ a b → M a b ≈ M (σ a) b
    same a b with a ≟ i
    ... | yes P.refl = eq b
    ... | no _ = refl

    collision : σ i P.≡ σ j
    collision with i ≟ i | j ≟ i
    ... | no ne | _ = ⊥-elim (ne P.refl)
    ... | yes _ | yes _ = P.refl
    ... | yes _ | no _ = P.refl

    hit = P.trans (lookup∘tabulate σ i) (P.trans collision (P.sym (lookup∘tabulate σ j)))

rows : ∀ {m r} (A : Matrix m r) (i : Fin r → Fin m) →
  ¬ (det (λ a → A (i a)) ≈ 0#) → ∀ {a b} → i a P.≡ i b → a P.≡ b
rows A i ne {a} {b} eq with <-cmp a b
... | tri≈ _ e _ = e
... | tri< lt _ _ = ⊥-elim (ne (repeated (λ x → A (i x)) {a} {b} lt
  (λ k → reflexive (P.cong (λ y → A y k) eq))))
... | tri> _ _ gt = ⊥-elim (ne (repeated (λ x → A (i x)) {b} {a} gt
  (λ k → reflexive (P.cong (λ y → A y k) (P.sym eq)))))

columns : ∀ {n r} (A : Matrix r n) (j : Fin r → Fin n) →
  ¬ (det (λ a b → A a (j b)) ≈ 0#) → ∀ {a b} → j a P.≡ j b → a P.≡ b
columns A j ne = rows (λ b a → A a b) j
  (λ z → ne (trans (sym (det-transpose (λ a b → A a (j b)))) z))
