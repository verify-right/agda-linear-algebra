{-# OPTIONS --safe --without-K #-}
-- Elementary operations on two rows (or columns) p ≠ q of a matrix,
-- given by a 2×2 block G = [[a, b], [c, d]]:
--   row p ← a·row p + b·row q,   row q ← c·row p + d·row q.
-- Swaps, adding a multiple of one row to another, negation and Bézout
-- steps are all of this form. Row operations commute with multiplication
-- on the right, and composing two operations on the same pair multiplies
-- their blocks. A column operation is the row operation on the transpose,
-- (rows G p q (Aᵀ))ᵀ; its laws follow (Matrix.Equivalence.transpose-op).
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Block {r ℓ} (R : CommutativeRing r ℓ) where

open CommutativeRing R
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable using (yes; no)
open import Relation.Nullary.Negation using (contradiction)
import Relation.Binary.PropositionalEquality as E
open import Matrix.Base semiring
open import Relation.Binary.Reasoning.Setoid setoid

record Block : Set r where
  constructor block
  field a b c d : Carrier
open Block public

-- The product H·G of 2×2 blocks.
infixl 7 _∘_
_∘_ : Block → Block → Block
H ∘ G = block (a H * a G + b H * c G) (a H * b G + b H * d G)
              (c H * a G + d H * c G) (c H * b G + d H * d G)

one : Block
one = block 1# 0# 0# 1#

-- Entrywise equality of blocks.
infix 4 _≈ᴮ_
record _≈ᴮ_ (G H : Block) : Set ℓ where
  field ≈a : a G ≈ a H ; ≈b : b G ≈ b H ; ≈c : c G ≈ c H ; ≈d : d G ≈ d H
open _≈ᴮ_ public

-- Choose by the position of i relative to p and q; p is tested first.
pick : ∀ {m} {X : Set r} (p q i : Fin m) → X → X → X → X
pick p q i xp xq x with i ≟ p | i ≟ q
... | yes _ | _ = xp
... | no _ | yes _ = xq
... | no _ | no _ = x

rows : ∀ {m n} → Block → Fin m → Fin m → Matrix m n → Matrix m n
rows G p q A i j = pick p q i (a G * A p j + b G * A q j) (c G * A p j + d G * A q j) (A i j)

cols : ∀ {m n} → Block → Fin n → Fin n → Matrix m n → Matrix m n
cols G p q A = rows G p q (A ᵀ) ᵀ

-- pick respects pointwise equality of its alternatives.
pick-cong : ∀ {m} (p q i : Fin m) {xp xp′ xq xq′ x x′} → xp ≈ xp′ → xq ≈ xq′ → x ≈ x′ →
  pick p q i xp xq x ≈ pick p q i xp′ xq′ x′
pick-cong p q i ep eq e with i ≟ p | i ≟ q
... | yes _ | _ = ep
... | no _ | yes _ = eq
... | no _ | no _ = e

pick-p : ∀ {m} {X : Set r} (p q : Fin m) {xp xq x : X} → pick p q p xp xq x E.≡ xp
pick-p p q with p ≟ p
... | yes _ = E.refl
... | no p≢p = contradiction E.refl p≢p

pick-q : ∀ {m} {X : Set r} (p q : Fin m) {xp xq x : X} → p E.≢ q → pick p q q xp xq x E.≡ xq
pick-q p q p≢q with q ≟ p | q ≟ q
... | yes q≡p | _ = contradiction (E.sym q≡p) p≢q
... | no _ | yes _ = E.refl
... | no _ | no q≢q = contradiction E.refl q≢q

pick-other : ∀ {m} {X : Set r} (p q i : Fin m) {xp xq x : X} → i E.≢ p → i E.≢ q → pick p q i xp xq x E.≡ x
pick-other p q i i≢p i≢q with i ≟ p | i ≟ q
... | yes i≡p | _ = contradiction i≡p i≢p
... | no _ | yes i≡q = contradiction i≡q i≢q
... | no _ | no _ = E.refl

private
  ≡⇒≈ : ∀ {x y} → x E.≡ y → x ≈ y
  ≡⇒≈ E.refl = refl

  -- Σ (s·xₗ + t·yₗ)·zₗ = s·Σ xₗzₗ + t·Σ yₗzₗ.
  lin : ∀ {k} s t (x y z : Fin k → Carrier) →
    s * sum (λ l → x l * z l) + t * sum (λ l → y l * z l) ≈ sum (λ l → (s * x l + t * y l) * z l)
  lin {k} s t x y z = begin
    s * sum (λ l → x l * z l) + t * sum (λ l → y l * z l)
      ≈⟨ +-cong (*-distribˡ-sum {k} s _) (*-distribˡ-sum {k} t _) ⟩
    sum (λ l → s * (x l * z l)) + sum (λ l → t * (y l * z l))
      ≈⟨ ∑-distrib-+ {k} _ _ ⟨
    sum (λ l → s * (x l * z l) + t * (y l * z l))
      ≈⟨ sum-cong-≋ {k} (λ l → trans (+-cong (sym (*-assoc _ _ _)) (sym (*-assoc _ _ _))) (sym (distribʳ _ _ _))) ⟩
    sum (λ l → (s * x l + t * y l) * z l) ∎
    where open import Algebra.Properties.Semiring.Sum semiring using (∑-distrib-+)

  -- h₁(g₁x + g₂y) + h₂(g₃x + g₄y) = (h₁g₁ + h₂g₃)x + (h₁g₂ + h₂g₄)y.
  expand : ∀ h₁ h₂ g₁ g₂ g₃ g₄ x y →
    h₁ * (g₁ * x + g₂ * y) + h₂ * (g₃ * x + g₄ * y) ≈ (h₁ * g₁ + h₂ * g₃) * x + (h₁ * g₂ + h₂ * g₄) * y
  expand h₁ h₂ g₁ g₂ g₃ g₄ x y = begin
    h₁ * (g₁ * x + g₂ * y) + h₂ * (g₃ * x + g₄ * y)
      ≈⟨ +-cong (distribˡ h₁ _ _) (distribˡ h₂ _ _) ⟩
    (h₁ * (g₁ * x) + h₁ * (g₂ * y)) + (h₂ * (g₃ * x) + h₂ * (g₄ * y))
      ≈⟨ A.interchange _ _ _ _ ⟩
    (h₁ * (g₁ * x) + h₂ * (g₃ * x)) + (h₁ * (g₂ * y) + h₂ * (g₄ * y))
      ≈⟨ +-cong (trans (+-cong (sym (*-assoc _ _ _)) (sym (*-assoc _ _ _))) (sym (distribʳ x _ _)))
                (trans (+-cong (sym (*-assoc _ _ _)) (sym (*-assoc _ _ _))) (sym (distribʳ y _ _))) ⟩
    (h₁ * g₁ + h₂ * g₃) * x + (h₁ * g₂ + h₂ * g₄) * y ∎
    where import Algebra.Properties.CommutativeSemigroup +-commutativeSemigroup as A

  unit : ∀ x y → 1# * x + 0# * y ≈ x
  unit x y = trans (+-cong (*-identityˡ x) (zeroˡ y)) (+-identityʳ x)

  unit′ : ∀ x y → 0# * x + 1# * y ≈ y
  unit′ x y = trans (+-cong (zeroˡ x) (*-identityˡ y)) (+-identityˡ y)

rows-cong : ∀ {m n} G (p q : Fin m) {A B : Matrix m n} → A ≋ B → rows G p q A ≋ rows G p q B
rows-cong G p q e i j = pick-cong p q i (+-cong (*-cong refl (e p j)) (*-cong refl (e q j)))
  (+-cong (*-cong refl (e p j)) (*-cong refl (e q j))) (e i j)

blocks-cong : ∀ {m n} {G H} (p q : Fin m) (A : Matrix m n) → G ≈ᴮ H → rows G p q A ≋ rows H p q A
blocks-cong p q A e i j = pick-cong p q i (+-cong (*-cong (≈a e) refl) (*-cong (≈b e) refl))
  (+-cong (*-cong (≈c e) refl) (*-cong (≈d e) refl)) refl

-- Row operations are left multiplications: they commute with A ↦ A·B.
rows-natural : ∀ {m k n} G (p q : Fin m) (A : Matrix m k) (B : Matrix k n) →
  rows G p q (A · B) ≋ rows G p q A · B
rows-natural {k = k} G p q A B i j with i ≟ p | i ≟ q
... | yes _ | _ = lin (a G) (b G) (A p) (A q) (λ l → B l j)
... | no _ | yes _ = lin (c G) (d G) (A p) (A q) (λ l → B l j)
... | no _ | no _ = refl

-- Composition on the same pair multiplies blocks.
rows-compose : ∀ {m n} H G {p q : Fin m} → p E.≢ q → (A : Matrix m n) →
  rows H p q (rows G p q A) ≋ rows (H ∘ G) p q A
rows-compose H G {p} {q} p≢q A i j with i ≟ p | i ≟ q
... | yes _ | _ = trans (+-cong (*-cong refl (≡⇒≈ (pick-p p q))) (*-cong refl (≡⇒≈ (pick-q p q p≢q))))
    (expand (a H) (b H) (a G) (b G) (c G) (d G) (A p j) (A q j))
... | no _ | yes _ = trans (+-cong (*-cong refl (≡⇒≈ (pick-p p q))) (*-cong refl (≡⇒≈ (pick-q p q p≢q))))
    (expand (c H) (d H) (a G) (b G) (c G) (d G) (A p j) (A q j))
... | no i≢p | no i≢q = refl

rows-one : ∀ {m n} {p q : Fin m} → p E.≢ q → (A : Matrix m n) → rows one p q A ≋ A
rows-one {p = p} {q} p≢q A i j with i ≟ p | i ≟ q
... | yes E.refl | _ = unit (A p j) (A q j)
... | no _ | yes E.refl = unit′ (A p j) (A q j)
... | no _ | no _ = refl

-- An inverse pair of blocks undoes itself.
rows-inverse : ∀ {m n} H G {p q : Fin m} → p E.≢ q → H ∘ G ≈ᴮ one → (A : Matrix m n) →
  rows H p q (rows G p q A) ≋ A
rows-inverse H G p≢q e A = ≋-trans (rows-compose H G p≢q A) (≋-trans (blocks-cong _ _ A e) (rows-one p≢q A))

-- Scaling one row or column by u.
scale-rows : ∀ {m n} → Carrier → Fin m → Matrix m n → Matrix m n
scale-rows u p A i j = pick p p i (u * A p j) (u * A p j) (A i j)

scale-cols : ∀ {m n} → Carrier → Fin n → Matrix m n → Matrix m n
scale-cols u p A = scale-rows u p (A ᵀ) ᵀ

scale-rows-cong : ∀ {m n} u (p : Fin m) {A B : Matrix m n} → A ≋ B → scale-rows u p A ≋ scale-rows u p B
scale-rows-cong u p e i j = pick-cong p p i (*-cong refl (e p j)) (*-cong refl (e p j)) (e i j)

scale-rows-natural : ∀ {m k n} u (p : Fin m) (A : Matrix m k) (B : Matrix k n) →
  scale-rows u p (A · B) ≋ scale-rows u p A · B
scale-rows-natural {k = k} u p A B i j with i ≟ p
... | yes _ = trans (*-distribˡ-sum {k} u _) (sum-cong-≋ {k} (λ l → sym (*-assoc _ _ _)))
... | no _ = refl

-- If v·u = 1, scaling by v undoes scaling by u.
scale-rows-inverse : ∀ {m n} u v (p : Fin m) → v * u ≈ 1# → (A : Matrix m n) →
  scale-rows v p (scale-rows u p A) ≋ A
scale-rows-inverse u v p e A i j with i ≟ p
... | yes E.refl = trans (*-cong refl (≡⇒≈ (pick-p p p))) (trans (sym (*-assoc v u _)) (trans (*-cong e refl) (*-identityˡ _)))
... | no _ = refl
