{-# OPTIONS --safe --without-K #-}
-- Valuation systems for the non-maximal orders ℤ[√(c²e)] ⊂ ℤ[√e].
--
-- The map φ(x + y√(c²e)) = x + (c·y)√e is an injective ring homomorphism preserving the norm. A `ValSystem`
-- of ℤ[√e] therefore pulls back along φ: the primes of the order are the restrictions of the primes of ℤ[√e], and
-- v_𝔭(a) := v_𝔭(φ a) is additive with Σ f·v = v_p(N a). This gives split, inert and ramified systems at every prime p
-- for d = c²e, in particular for p² ∣ d, where ℤ[√d] is not the maximal order and its own ideals are not invertible.
-- The ideals used are primes of the overorder, not ideals of ℤ[√d]; for a bound on v_𝔭(a) this is the relevant choice.
module Arithmetic.QuadraticNonMaximal where

open import Data.Nat.Base as ℕ using (ℕ; _+_; _*_; NonZero)
open import Data.Integer.Base as ℤ using (ℤ; +_) renaming (_+_ to _+ᶻ_; _*_ to _*ᶻ_; _-_ to _-ᶻ_; ∣_∣ to ∣_∣ᶻ)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as P using (_≡_; _≢_; refl)
open import Data.Nat.Primality using (Prime)
open import Arithmetic.PrimeBudget using (base)
open import Arithmetic.RationalProductFormula using (val)
open import Arithmetic.QuadraticIntegerNorm using (Z[√_]; _+√_; _⊗_; norm; Regular; regular-mul; w)
open import Arithmetic.HeightLeIdeal using (ValSystem)
open Z[√_] using (re; im)
open ValSystem

module _ (c e : ℤ) where

  D : ℤ
  D = (c *ᶻ c) *ᶻ e

  φ : Z[√ D ] → Z[√ e ]
  φ a = re a +√ (c *ᶻ im a)

  φ-norm : ∀ a → norm (φ a) ≡ norm a
  φ-norm (x +√ y) = go c e x y
    where go : ∀ c e x y → x *ᶻ x -ᶻ e *ᶻ ((c *ᶻ y) *ᶻ (c *ᶻ y)) ≡ x *ᶻ x -ᶻ ((c *ᶻ c) *ᶻ e) *ᶻ (y *ᶻ y)
          go = solve-∀

  φ-mul : ∀ a b → φ (a ⊗ b) ≡ φ a ⊗ φ b
  φ-mul (x +√ y) (u +√ v) = P.cong₂ _+√_ (go1 c e x y u v) (go2 c x y u v)
    where go1 : ∀ c e x y u v → x *ᶻ u +ᶻ ((c *ᶻ c) *ᶻ e) *ᶻ (y *ᶻ v) ≡ x *ᶻ u +ᶻ e *ᶻ ((c *ᶻ y) *ᶻ (c *ᶻ v))
          go1 = solve-∀
          go2 : ∀ c x y u v → c *ᶻ (x *ᶻ v +ᶻ y *ᶻ u) ≡ x *ᶻ (c *ᶻ v) +ᶻ (c *ᶻ y) *ᶻ u
          go2 = solve-∀

  private
    nzr : ∀ (a : Z[√ e ]) → Regular a → NonZero ∣ norm a ∣ᶻ
    nzr a r = ℕ.≢-nonZero r
    nzr′ : ∀ (a : Z[√ D ]) → Regular a → NonZero ∣ norm a ∣ᶻ
    nzr′ a r = ℕ.≢-nonZero r

  -- w depends on a only through N a.
  w-norm : ∀ q (x : Z[√ e ]) (y : Z[√ D ]) (rx : Regular x) (ry : Regular y) → norm x ≡ norm y → w q x rx ≡ w q y ry
  w-norm q x y rx ry eq = go (norm x) (norm y) {{nzr x rx}} {{nzr′ y ry}} eq
    where go : ∀ m n .{{_ : NonZero ∣ m ∣ᶻ}} .{{_ : NonZero ∣ n ∣ᶻ}} → m ≡ n → val q ∣ m ∣ᶻ ≡ val q ∣ n ∣ᶻ
          go m .m refl = refl

  reg-φ : ∀ a → Regular a → Regular (φ a)
  reg-φ a r = P.subst (λ z → ∣ z ∣ᶻ ≢ 0) (P.sym (φ-norm a)) r

  -- Pullback of a valuation system along φ.
  pullback : ∀ {q} → ValSystem e q → ValSystem D q
  pullback {q} S = record
    { n = n S ; f = f S
    ; v = λ a r i → v S (φ a) (reg-φ a r) i
    ; v-irr = λ a r r′ i → v-irr S (φ a) (reg-φ a r) (reg-φ a r′) i
    ; v-mul = λ a b ra rb i → P.trans (v-cong (φ-mul a b) (reg-φ (a ⊗ b) (regular-mul a b ra rb)) (regular-mul (φ a) (φ b) (reg-φ a ra) (reg-φ b rb)) i) (v-mul S (φ a) (φ b) (reg-φ a ra) (reg-φ b rb) i)
    ; sum = λ a ra → P.trans (sum S (φ a) (reg-φ a ra)) (w-norm q (φ a) a (reg-φ a ra) ra (φ-norm a)) }
    where
    v-cong : ∀ {x y : Z[√ e ]} → x ≡ y → ∀ rx ry i → v S x rx i ≡ v S y ry i
    v-cong refl rx ry i = v-irr S _ rx ry i
