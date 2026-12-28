{-# OPTIONS --safe --without-K #-}
-- Nullity of a matrix whose rows are scaled unit rows, over a finite field.
--
-- `LinearAlgebra.DiagonalNullity` treats square diagonal matrices. A Smith normal form is rectangular (m × n),
-- with entries d₁,…,d_r on the diagonal and zero elsewhere, so some columns carry no row at all.
-- Let `pos` enumerate injectively columns of H that vanish entirely (`vanishes`). Every other column j has a row i
-- that meets x only in column j with a nonzero coefficient: H i j ≠ 0 and dot (H i) x = H i j · x j for all x
-- (`locate`). Then the kernel of H is spanned by the unit vectors at `pos`:
--     `sparse-nullity`:  nullity H ≡ z.
-- With rank + nullity = n (`Solve.rank-nullity`) this gives rank H = n − z.
-- The proof is that of `DiagonalNullity.diagonal-nullity` with the row→column map c in place of the identity.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Arithmetic.SparseNullity {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-col; dot-sym)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (kernel-nullity)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (0#; 1#; zeroˡ; zeroʳ; *-identityˡ; *-assoc; *-comm)

private
  K = Fin q

  Id-off : ∀ n (i j : Fin n) → i ≢ j → Id n i j ≡ 0#
  Id-off n i j ne with i ≟ j
  ... | yes e = ⊥-elim (ne e)
  ... | no _ = refl

  Id-diag : ∀ n (i j : Fin n) → i ≡ j → Id n i j ≡ 1#
  Id-diag n i j e with i ≟ j
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne e)

  cancel : ∀ {a b} → a ≢ 0# → a ⊗ b ≡ 0# → b ≡ 0#
  cancel {a} {b} nz ab with inverse a nz
  ... | y , ay = trans (sym (*-identityˡ b))
    (trans (cong (_⊗ b) (trans (sym ay) (*-comm a y)))
      (trans (*-assoc y a b) (trans (cong (y ⊗_) ab) (zeroʳ y))))

  dot-zeroˡ : ∀ {n} (x : Row n) → dot {n} (λ _ → 0#) x ≡ 0#
  dot-zeroˡ {n} x = trans (sum-cong-≋ {n} (λ i → zeroˡ (x i))) (zeros n)
    where
    open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid Field)
      using (sum-cong-≋) renaming (sum-replicate-zero to zeros)

module _ {m n z} (H : Matrix m n) (pos : Fin z → Fin n)
  (pos-inj : ∀ {k l} → pos k ≡ pos l → k ≡ l)
  (vanishes : ∀ i k → H i (pos k) ≡ 0#)
  (locate : ∀ j → (Σ (Fin z) λ k → pos k ≡ j) ⊎
    (Σ (Fin m) λ i → H i j ≢ 0# × (∀ x → dot (H i) x ≡ H i j ⊗ x j))) where

  private
    E : Matrix n z
    E j k = Id n j (pos k)

    Dm : Matrix z n
    Dm k i = Id n (pos k) i

    HE : ∀ i k → (H ∙ E) i k ≡ 0#
    HE i k = trans (dot-col (H i) (pos k)) (vanishes i k)

    DE : ∀ k l → (Dm ∙ E) k l ≡ Id z k l
    DE k l = trans (dot-col (Id n (pos k)) (pos l)) (match k l)
      where
      match : ∀ k l → Id n (pos k) (pos l) ≡ Id z k l
      match k l with k ≟ l
      ... | yes e = Id-diag n (pos k) (pos l) (cong pos e)
      ... | no ne = Id-off n (pos k) (pos l) (λ e → ne (pos-inj e))

    spanning : ∀ x → Kernel H x → ∀ j → dot (E j) (λ i → dot (Dm i) x) ≡ x j
    spanning x ker j = trans (dot-cong (E j) (λ i → dot-row (pos i) x)) (pick j (locate j))
      where
      pick : ∀ j → (Σ (Fin z) λ k → pos k ≡ j) ⊎
        (Σ (Fin m) λ i → H i j ≢ 0# × (∀ x → dot (H i) x ≡ H i j ⊗ x j)) →
        dot (E j) (λ k → x (pos k)) ≡ x j
      pick j (inj₁ (k₀ , e)) = trans (trans (dot-sym (E j) (λ k → x (pos k)))
        (trans (dot-cong (λ k → x (pos k)) (λ k → row-eq k)) (dot-sym (λ k → x (pos k)) (Id z k₀))))
        (trans (dot-row k₀ (λ k → x (pos k))) (cong x e))
        where
        row-eq : ∀ k → E j k ≡ Id z k₀ k
        row-eq k with k₀ ≟ k
        ... | yes eq = Id-diag n j (pos k) (trans (sym e) (cong pos eq))
        ... | no ne = Id-off n j (pos k) (λ bad → ne (pos-inj (trans e bad)))
      pick j (inj₂ (i , nz , rd)) = trans (trans (dot-sym (E j) (λ k → x (pos k)))
        (trans (dot-cong (λ k → x (pos k)) (λ k → kill k)) (dot-sym (λ k → x (pos k)) (λ _ → 0#))))
        (trans (dot-zeroˡ (λ k → x (pos k))) (sym x0))
        where
        x0 : x j ≡ 0#
        x0 = cancel nz (trans (sym (rd x)) (ker i))
        -- an enumerated column vanishes, so j is not enumerated.
        kill : ∀ k → E j k ≡ 0#
        kill k = Id-off n j (pos k) (λ e → nz (trans (cong (H i) e) (vanishes i k)))

  sparse-nullity : Solve.nullity H ≡ z
  sparse-nullity = kernel-nullity H E Dm HE DE spanning
