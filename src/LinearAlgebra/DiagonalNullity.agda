{-# OPTIONS --safe --without-K #-}
-- The nullity of a diagonal matrix over a finite field is the number of zero entries.
--
-- For d : Fin n → 𝔽_q let diag d be the n × n matrix with d i on the diagonal. Given an enumeration `pos` of the
-- positions where d vanishes — injective, hitting only zeros, and such that every other position carries a nonzero
-- entry (`locate`) — the kernel of diag d is spanned by the unit vectors at those positions, so
--     `diagonal-nullity`:  nullity (diag d) ≡ z,
-- where z is the length of the enumeration. The proof supplies the parametrization (E, D) of
-- `LinearAlgebra.KernelDimension.kernel-nullity`: E places unit vectors at the enumerated positions and D reads those
-- coordinates. No kernel elements are counted.
--
-- Why the enumeration is a hypothesis: filtering `Fin n` by a decidable predicate and proving the length of the
-- result is bookkeeping that the caller usually has for free — for a Smith diagonal the zero positions, or the
-- positions divisible by p after reduction, are known explicitly.
--
-- Use: with `Arithmetic.PrimeDefect` in agda-tensor-geometry this gives the base-change count. For a Smith form
-- D = diag(d₁,…,d_n) over ℤ reduced modulo a prime p, the entries that vanish are exactly those with p ∣ dᵢ, so the
-- rank drops by #{i : p ∣ dᵢ}, which is the length of Tor₁(coker D, 𝔽_p).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.DiagonalNullity {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Properties using (_≟_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no; does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; subst)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-col; dot-sym)
open import LinearAlgebra.KernelDimension isField inverse nontrivial using (kernel-nullity)
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing Field using (0#; 1#; zeroˡ; zeroʳ; *-identityˡ; *-assoc; *-comm)

private
  K = Fin q

  -- Off-diagonal entries of the identity vanish.
  Id-off : ∀ n (i j : Fin n) → i ≢ j → Id n i j ≡ 0#
  Id-off n i j ne with i ≟ j
  ... | yes e = ⊥-elim (ne e)
  ... | no _ = refl

  Id-diag : ∀ n (i j : Fin n) → i ≡ j → Id n i j ≡ 1#
  Id-diag n i j e with i ≟ j
  ... | yes _ = refl
  ... | no ne = ⊥-elim (ne e)

  -- A field has no zero divisors.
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

diag : ∀ {n} → (Fin n → K) → Matrix n n
diag {n} d i j = d i ⊗ Id n i j

-- The diagonal entry is read off by pairing with the unit vector.
diag-dot : ∀ {n} (d : Fin n → K) (i : Fin n) (x : Row n) → dot (diag d i) x ≡ d i ⊗ x i
diag-dot {n} d i x = trans (dot-scale (d i) (Id n i) x) (cong (d i ⊗_) (dot-row i x))

module _ {n z} (d : Fin n → K) (pos : Fin z → Fin n)
  (pos-inj : ∀ {k l} → pos k ≡ pos l → k ≡ l)
  (zero-at : ∀ k → d (pos k) ≡ 0#)
  (locate : ∀ i → (Σ (Fin z) λ k → pos k ≡ i) ⊎ (d i ≢ 0#)) where

  private
    E : Matrix n z
    E j k = Id n j (pos k)

    Dm : Matrix z n
    Dm k i = Id n (pos k) i

    HE : ∀ i k → (diag d ∙ E) i k ≡ 0#
    HE i k = trans (trans (dot-scale (d i) (Id n i) (λ j → Id n j (pos k)))
                          (cong (d i ⊗_) (dot-col (Id n i) (pos k)))) (vanish i k)
      where
      vanish : ∀ i k → (d i ⊗ Id n i (pos k)) ≡ 0#
      vanish i k with i ≟ pos k
      ... | yes e = trans (cong (_⊗ _) (trans (cong d e) (zero-at k))) (zeroˡ _)
      ... | no _ = zeroʳ _

    DE : ∀ k l → (Dm ∙ E) k l ≡ Id z k l
    DE k l = trans (dot-col (Id n (pos k)) (pos l)) (match k l)
      where
      match : ∀ k l → Id n (pos k) (pos l) ≡ Id z k l
      match k l with k ≟ l
      ... | yes e = Id-diag n (pos k) (pos l) (cong pos e)
      ... | no ne = Id-off n (pos k) (pos l) (λ e → ne (pos-inj e))

    -- Coordinates of a kernel vector at the enumerated positions.
    spanning : ∀ x → Kernel (diag d) x → ∀ j → dot (E j) (λ i → dot (Dm i) x) ≡ x j
    spanning x ker j = trans (dot-cong (E j) (λ i → dot-row (pos i) x)) (pick j (locate j))
      where
      zero-outside : ∀ i → d i ≢ 0# → x i ≡ 0#
      zero-outside i nz = cancel nz (trans (sym (diag-dot d i x)) (ker i))

      pick : ∀ j → (Σ (Fin z) λ k → pos k ≡ j) ⊎ (d j ≢ 0#) → dot (E j) (λ k → x (pos k)) ≡ x j
      pick j (inj₁ (k₀ , e)) = trans (trans (dot-sym (E j) (λ k → x (pos k)))
        (trans (dot-cong (λ k → x (pos k)) (λ k → row-eq k)) (dot-sym (λ k → x (pos k)) (Id z k₀))))
        (trans (dot-row k₀ (λ k → x (pos k))) (cong x e))
        where
        row-eq : ∀ k → E j k ≡ Id z k₀ k
        row-eq k with k₀ ≟ k
        ... | yes eq = Id-diag n j (pos k) (trans (sym e) (cong pos eq))
        ... | no ne = Id-off n j (pos k) (λ bad → ne (pos-inj (trans e bad)))
      pick j (inj₂ nz) = trans (trans (dot-sym (E j) (λ k → x (pos k)))
        (trans (dot-cong (λ k → x (pos k)) (λ k → kill k)) (dot-sym (λ k → x (pos k)) (λ _ → 0#))))
        (trans (dot-zeroˡ (λ k → x (pos k))) (sym (zero-outside j nz)))
        where
        kill : ∀ k → E j k ≡ 0#
        kill k = Id-off n j (pos k) (λ e → nz (trans (cong d e) (zero-at k)))

  diagonal-nullity : Solve.nullity (diag d) ≡ z
  diagonal-nullity = kernel-nullity (diag d) E Dm HE DE spanning
