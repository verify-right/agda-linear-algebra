{-# OPTIONS --safe --without-K #-}
-- Replacing one column of the identity: an invertible matrix sending e_i to x.
--
-- For a pivot i and a vector x with x_i ≠ 0, `colrep i x` is the identity with column i replaced by x. Its inverse
-- is `colrep i u` with u_i = x_i⁻¹ and u_a = −x_a x_i⁻¹ (a ≠ i): both products equal the identity (`colrep-inverse`).
-- Row formula: (colrep i x · y)_a = [a ≠ i] y_a + x_a y_i (`colrep-dot`).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.ColumnReplace {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; dot-add; dot-scale)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-sym)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_)
open CommutativeRing Field using (_+_; _*_; -_; 0#; 1#; zeroˡ; zeroʳ; *-identityʳ; +-identityˡ; +-identityʳ; -‿inverseˡ; -‿inverseʳ; *-comm)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
  using (sum-cong-≋) renaming (sum-replicate-zero to sum-zero)

sel : ∀ {A : Set} {P : Set} → Dec P → A → A → A
sel (yes _) u w = u
sel (no _) u w = w

private
  dot-zeroˡ : ∀ {n} (r x : Row n) → (∀ i → r i ≡ 0#) → dot r x ≡ 0#
  dot-zeroˡ {n} r x z = trans (sum-cong-≋ {n} (λ i → trans (cong (_* _) (z i)) (zeroˡ _))) (sum-zero n)

  dot-congˡ : ∀ {n} (r s x : Row n) → (∀ i → r i ≡ s i) → dot r x ≡ dot s x
  dot-congˡ r s x e = trans (dot-sym r x) (trans (dot-cong x e) (dot-sym x s))

  Id-diag : ∀ {n} (i : Fin n) → Id n i i ≡ 1#
  Id-diag i with i ≟ i
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne refl)

  Id-off : ∀ {n} {i j : Fin n} → i ≢ j → Id n i j ≡ 0#
  Id-off {i = i} {j} ne with i ≟ j
  ... | yes e = ⊥-elim (ne e)
  ... | no _ = refl

-- The identity with column i replaced by x.
colrep : ∀ {n} → Fin n → Row n → Matrix n n
colrep i x a c = sel (c ≟ i) (x a) (Id _ a c)

module _ {n} (i : Fin n) (x : Row n) where

  private
    piece : Row n → Fin n → Row n
    piece _ a c = sel (c ≟ i) 0# (Id n a c)

    piece-dot : ∀ a y → dot (piece x a) y ≡ sel (a ≟ i) 0# (y a)
    piece-dot a y with a ≟ i
    ... | yes refl = dot-zeroˡ _ y (λ c → go c)
      where
      go : ∀ c → sel (c ≟ a) 0# (Id n a c) ≡ 0#
      go c with c ≟ a
      ... | yes _ = refl
      ... | no ne = Id-off (λ e → ne (sym e))
    ... | no ne = trans (dot-congˡ _ _ y go) (dot-row a y)
      where
      go : ∀ c → sel (c ≟ i) 0# (Id n a c) ≡ Id n a c
      go c with c ≟ i
      ... | yes refl = sym (Id-off ne)
      ... | no _ = refl

    split : ∀ a c → colrep i x a c ≡ sel (c ≟ i) 0# (Id n a c) + x a * Id n i c
    split a c with c ≟ i
    ... | yes refl = trans (sym (+-identityˡ _)) (cong (0# +_) (trans (sym (*-identityʳ _)) (cong (x a *_) (sym (Id-diag c)))))
    ... | no ne = trans (sym (+-identityʳ _)) (cong (_ +_) (trans (sym (zeroʳ _)) (cong (x a *_) (sym (Id-off (λ e → ne (sym e)))))))

  -- (colrep i x · y)_a = [a ≠ i] y_a + x_a y_i.
  colrep-dot : ∀ a y → dot (colrep i x a) y ≡ sel (a ≟ i) 0# (y a) + x a * y i
  colrep-dot a y = trans (dot-congˡ _ _ y (split a))
    (trans (dot-add (piece x a) (λ c → x a * Id n i c) y)
      (cong₂ _+_ (piece-dot a y) (trans (dot-scale (x a) (Id n i) y) (cong (x a *_) (dot-row i y)))))

-- Products of two column replacements at the same pivot are the identity when x_i u_i = 1 and u_a + x_a u_i = 0
-- for a ≠ i.
module _ {n} (i : Fin n) (x u : Row n) (p : x i * u i ≡ 1#) (r : ∀ a → a ≢ i → u a + x a * u i ≡ 0#) where

  colrep-prod : colrep i x ∙ colrep i u ≈ Id n
  colrep-prod a b = trans (colrep-dot i x a (λ c → colrep i u c b)) (go a b (a ≟ i) (b ≟ i))
    where
    go : ∀ a b (da : Dec (a ≡ i)) (db : Dec (b ≡ i)) →
      sel da 0# (sel db (u a) (Id n a b)) + x a * sel db (u i) (Id n i b) ≡ Id n a b
    go a b (yes refl) (yes refl) = trans (cong₂ _+_ refl p) (trans (+-identityˡ 1#) (sym (Id-diag a)))
    go a b (yes refl) (no nb) = trans (cong₂ _+_ refl (trans (cong (x a *_) (Id-off (λ e → nb (sym e)))) (zeroʳ _)))
      (trans (+-identityˡ 0#) (sym (Id-off (λ e → nb (sym e)))))
    go a b (no na) (yes refl) = trans (r a na) (sym (Id-off na))
    go a b (no na) (no nb) = trans (cong₂ _+_ refl (trans (cong (x a *_) (Id-off (λ e → nb (sym e)))) (zeroʳ _)))
      (trans (+-identityʳ _) refl)

-- The inverse of colrep i x.
module _ {n} (i : Fin n) (x : Row n) (ι : Fin q) (xι : x i * ι ≡ 1#) where

  inv-col : Row n
  inv-col a = sel (a ≟ i) ι (- (x a * ι))

  private
    pivot : inv-col i ≡ ι
    pivot with i ≟ i
    ... | yes _ = refl
    ... | no ne = ⊥-elim (ne refl)

    off : ∀ a → a ≢ i → inv-col a ≡ - (x a * ι)
    off a ne with a ≟ i
    ... | yes e = ⊥-elim (ne e)
    ... | no _ = refl

  colrep-inverseʳ : colrep i x ∙ colrep i inv-col ≈ Id n
  colrep-inverseʳ = colrep-prod i x inv-col (trans (cong (x i *_) pivot) xι)
    (λ a ne → trans (cong₂ _+_ (off a ne) (cong (x a *_) pivot)) (-‿inverseˡ (x a * ι)))

  colrep-inverseˡ : colrep i inv-col ∙ colrep i x ≈ Id n
  colrep-inverseˡ = colrep-prod i inv-col x (trans (cong (_* x i) pivot) (trans (*-comm ι (x i)) xι))
    (λ a ne → trans (cong₂ _+_ refl (cong (_* x i) (off a ne)))
      (trans (cong (x a +_) (solve 3 (λ c d e → (:- (c :* d)) :* e := :- (c :* (d :* e))) refl (x a) ι (x i)))
        (trans (cong (λ t → x a + - (x a * t)) (trans (*-comm ι (x i)) xι))
          (trans (cong (x a +_) (cong -_ (*-identityʳ (x a)))) (-‿inverseʳ (x a))))))
