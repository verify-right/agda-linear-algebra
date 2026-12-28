{-# OPTIONS --safe --without-K #-}
-- Independence of a combined basis (w, u, v) for a sum of two column spans.
--
-- Let W, U, V be matrices with n rows over a commutative ring. Suppose
--   * the columns of [W | U] are linearly independent,
--   * the columns of [W | V] are linearly independent,
--   * every vector in both span [W | U] and span [W | V] lies in span W.
-- Then the columns of [W | U | V] are linearly independent (`sum-independent`).
-- Proof. Let W·a + U·b + V·c = 0. Then U·b = −W·a − V·c lies in both spans, so U·b = W·z. Independence
-- of [W | U] applied to −W·z + U·b = 0 gives b = 0. Now W·a + V·c = 0, and independence of [W | V]
-- gives a = 0 and c = 0.
-- No division, rank or finiteness argument is used, so the result holds over every commutative ring.
-- Reference: the basis argument for dim(S + T) + dim(S ∩ T) = dim S + dim T, e.g. S. Axler, Linear Algebra
-- Done Right, 4th ed. (open access, https://linear.axler.net), 2.43.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.SumIndependence {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (_↑ˡ_; _↑ʳ_)
open import Data.Product.Base using (∃; _,_; _×_; proj₁; proj₂)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Group +-group using (inverseˡ-unique)
open import Algebra.Properties.AbelianGroup +-abelianGroup using (⁻¹-∙-comm)
open import Matrix.Base semiring
open import Matrix.BlockCat semiring using (hcat; vcat; hcat-vcat; hcat-↑ˡ; hcat-↑ʳ; vcat-↑ˡ; vcat-↑ʳ; fin-cases)
open import Algebra.FinSumBlocks +-monoid using () renaming (sum-+ to sum-split)
open import Matrix.Negation ring using (negM; negM-·ʳ)

-- The columns of A are linearly independent: A has trivial kernel.
Independent : ∀ {m n} → Matrix m n → Set (c ⊔ ℓ)
Independent {n = n} A = ∀ (X : Matrix n 1) → A · X ≋ O → X ≋ O

-- A matrix with a left inverse has independent columns.
left-inverse-independent : ∀ {m n} {A : Matrix m n} (M : Matrix n m) → M · A ≋ I → Independent A
left-inverse-independent {A = A} M e X z = ≋-trans (≋-sym (·-identityˡ X))
  (≋-trans (·-cong {B = X} (≋-sym e) ≋-refl)
    (≋-trans (·-assoc M A X) (≋-trans (·-cong {A = M} ≋-refl z) (·-zeroʳ M))))

-- y lies in the column span of A.
InSpan : ∀ {m n} → Matrix m n → Matrix m 1 → Set (c ⊔ ℓ)
InSpan {n = n} A y = ∃ λ (X : Matrix n 1) → A · X ≋ y

-- span A ∩ span B ⊆ span W.
MeetsIn : ∀ {m p q r} → Matrix m p → Matrix m q → Matrix m r → Set (c ⊔ ℓ)
MeetsIn A B W = ∀ y → InSpan A y → InSpan B y → InSpan W y

-- [A | B]·X = A·X₁ + B·X₂ for the two blocks X₁, X₂ of X.
hcat-split : ∀ {m p q n} (A : Matrix m p) (B : Matrix m q) (X : Matrix (p ℕ.+ q) n) i j →
  (hcat A B · X) i j ≈ (A · (λ k → X (k ↑ˡ q))) i j + (B · (λ k → X (p ↑ʳ k))) i j
hcat-split {p = p} {q} A B X i j = trans (sum-split p q _)
  (+-cong (sum-cong-≋ {p} (λ k → *-congʳ (reflexive (hcat-↑ˡ A B i k))))
          (sum-cong-≋ {q} (λ k → *-congʳ (reflexive (hcat-↑ʳ A B i k)))))

-- Independence of [A | B], read on the two blocks.
independent-blocks : ∀ {m p q} {A : Matrix m p} {B : Matrix m q} → Independent (hcat A B) →
  ∀ X Y → (∀ i j → (A · X) i j + (B · Y) i j ≈ 0#) → X ≋ O × Y ≋ O
independent-blocks {p = p} {q} {A} {B} ind X Y e =
  (λ i j → trans (reflexive (P.sym (vcat-↑ˡ X Y i j))) (zero-stack (i ↑ˡ q) j)) ,
  (λ i j → trans (reflexive (P.sym (vcat-↑ʳ X Y i j))) (zero-stack (p ↑ʳ i) j))
  where
  zero-stack : vcat X Y ≋ O
  zero-stack = ind (vcat X Y) (λ i j → trans (hcat-vcat A B X Y i j) (e i j))

private
  -- p + r + t = 0 gives −p − t = r.
  middle : ∀ p r t → (p + r) + t ≈ 0# → - p + - t ≈ r
  middle p r t e = begin
    - p + - t    ≈⟨ ⁻¹-∙-comm p t ⟩
    - (p + t)    ≈⟨ sym (inverseˡ-unique r (p + t) (trans swap e)) ⟩
    r            ∎
    where
    swap : r + (p + t) ≈ (p + r) + t
    swap = trans (sym (+-assoc r p t)) (+-congʳ (+-comm r p))

module _ {n p q m} {W : Matrix n p} {U : Matrix n q} {V : Matrix n m}
  (indU : Independent (hcat W U)) (indV : Independent (hcat W V))
  (meet : MeetsIn (hcat W U) (hcat W V) W) where

  private
    module Relation (a : Matrix p 1) (b : Matrix q 1) (c : Matrix m 1)
      (e : ∀ i j → ((W · a) i j + (U · b) i j) + (V · c) i j ≈ 0#) where

      in-U : InSpan (hcat W U) (U · b)
      in-U = vcat O b , λ i j → trans (hcat-vcat W U O b i j)
        (trans (+-congʳ (·-zeroʳ W i j)) (+-identityˡ _))

      in-V : InSpan (hcat W V) (U · b)
      in-V = vcat (negM a) (negM c) , λ i j → trans (hcat-vcat W V (negM a) (negM c) i j)
        (trans (+-cong (negM-·ʳ W a i j) (negM-·ʳ V c i j)) (middle _ _ _ (e i j)))

      b-zero : b ≋ O
      b-zero = from (meet (U · b) in-U in-V)
        where
        from : InSpan W (U · b) → b ≋ O
        from (z , h) = proj₂ (independent-blocks indU (negM z) b (λ i j →
          trans (+-cong (trans (negM-·ʳ W z i j) (-‿cong (h i j))) refl) (-‿inverseˡ _)))

      ends : a ≋ O × c ≋ O
      ends = independent-blocks indV a c (λ i j → trans (+-congʳ (sym (drop i j))) (e i j))
        where
        drop : ∀ i j → (W · a) i j + (U · b) i j ≈ (W · a) i j
        drop i j = trans (+-congˡ (trans (·-cong {A = U} ≋-refl b-zero i j) (·-zeroʳ U i j))) (+-identityʳ _)

  -- The columns of [W | U | V] are linearly independent.
  sum-independent : Independent (hcat (hcat W U) V)
  sum-independent X e = fin-cases (p ℕ.+ q) m (λ i → ∀ j → X i j ≈ 0#)
    (fin-cases p q (λ i → ∀ j → X (i ↑ˡ m) j ≈ 0#) (proj₁ R′.ends) R′.b-zero) (proj₂ R′.ends)
    where
    top : Matrix (p ℕ.+ q) 1
    top k = X (k ↑ˡ m)
    module R′ = Relation (λ k → top (k ↑ˡ q)) (λ k → top (p ↑ʳ k)) (λ k → X ((p ℕ.+ q) ↑ʳ k))
      (λ i j → trans (+-congʳ (sym (hcat-split W U top i j)))
        (trans (sym (hcat-split (hcat W U) V X i j)) (e i j)))
