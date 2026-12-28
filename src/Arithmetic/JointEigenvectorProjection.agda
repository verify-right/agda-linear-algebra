{-# OPTIONS --safe --without-K #-}

-- A joint eigenvector in the span of joint eigenvectors uses only the vectors with its eigenvalues.
--
-- Let X_m be linear operators on functions A → ℚ and let w_k be functions with X_m w_k = c_k(m) w_k for
-- all m.  If h = Σ_j q_j w_{k_j} satisfies X_m h = α(m) h for all m, then h is a combination of the w_k with
-- c_k = α (`project`).  The w_k need not be independent, and no eigenspace decomposition is assumed.
--
-- Proof.  Suppose k occurs in the sum and a = c_k(m) ≠ α(m).  The operator S = (X_m − a) / (α(m) − a)
-- fixes h, sends w_k to 0 and multiplies every other w_j by a scalar.  So S h = h is a combination with
-- the same vectors except w_k.  Repeat for the remaining terms.
--
-- `Spanned` is the span of a family of functions, with its closure properties.
-- Reference: S. Axler, Linear Algebra Done Right, 4th ed. (2024), 5.11 (linear independence of
-- eigenvectors), https://linear.axler.net/.

module Arithmetic.JointEigenvectorProjection where

open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ; 1ℚ; 1/_; ≢-nonZero)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

------------------------------------------------------------------------
-- The span of a family of functions

module _ {A K : Set} (w : K → A → ℚ) where

  -- Σ_j q_j w_{k_j}
  linearCombination : List (ℚ × K) → A → ℚ
  linearCombination []            a = 0ℚ
  linearCombination ((q , k) ∷ l) a = q ℚ.* w k a ℚ.+ linearCombination l a

  -- multiply the coefficient of w_k by φ k
  weight : (K → ℚ) → List (ℚ × K) → List (ℚ × K)
  weight φ = map (λ p → φ (proj₂ p) ℚ.* proj₁ p , proj₂ p)

  combination-++ : ∀ l l′ a → linearCombination (l ++ l′) a ≡ linearCombination l a ℚ.+ linearCombination l′ a
  combination-++ []            l′ a = sym (QP.+-identityˡ _)
  combination-++ ((q , k) ∷ l) l′ a = trans (cong (λ z → q ℚ.* w k a ℚ.+ z) (combination-++ l l′ a))
    (sym (QP.+-assoc (q ℚ.* w k a) (linearCombination l a) (linearCombination l′ a)))

  combination-scale : ∀ c l a → linearCombination (weight (λ _ → c) l) a ≡ c ℚ.* linearCombination l a
  combination-scale c []            a = sym (QP.*-zeroʳ c)
  combination-scale c ((q , k) ∷ l) a = trans
    (cong₂ ℚ._+_ (QP.*-assoc c q (w k a)) (combination-scale c l a))
    (sym (QP.*-distribˡ-+ c (q ℚ.* w k a) (linearCombination l a)))

  Spanned : (A → ℚ) → Set
  Spanned f = ∃ λ l → ∀ a → f a ≡ linearCombination l a

  spanned-cong : ∀ {f g : A → ℚ} → (∀ a → f a ≡ g a) → Spanned g → Spanned f
  spanned-cong e (l , h) = l , λ a → trans (e a) (h a)

  spanned-0 : Spanned (λ _ → 0ℚ)
  spanned-0 = [] , λ _ → refl

  spanned-term : ∀ k → Spanned (w k)
  spanned-term k = (1ℚ , k) ∷ [] , λ a → sym (trans (QP.+-identityʳ _) (QP.*-identityˡ (w k a)))

  spanned-+ : ∀ {f g : A → ℚ} → Spanned f → Spanned g → Spanned (λ a → f a ℚ.+ g a)
  spanned-+ (l , h) (l′ , h′) = l ++ l′ , λ a → trans (cong₂ ℚ._+_ (h a) (h′ a)) (sym (combination-++ l l′ a))

  spanned-* : ∀ c {f : A → ℚ} → Spanned f → Spanned (λ a → c ℚ.* f a)
  spanned-* c (l , h) = weight (λ _ → c) l , λ a → trans (cong (c ℚ.*_) (h a)) (sym (combination-scale c l a))

------------------------------------------------------------------------
-- Projection to the matching eigenvectors

record Linear {A : Set} (X : (A → ℚ) → A → ℚ) : Set where
  field
    cong-≗ : ∀ {f g : A → ℚ} → (∀ a → f a ≡ g a) → ∀ a → X f a ≡ X g a
    add    : ∀ (f g : A → ℚ) a → X (λ b → f b ℚ.+ g b) a ≡ X f a ℚ.+ X g a
    mul    : ∀ c (f : A → ℚ) a → X (λ b → c ℚ.* f b) a ≡ c ℚ.* X f a

private
  zero-term : ∀ ρ a q x z → (ρ ℚ.* (a ℚ.+ ℚ.- a)) ℚ.* q ℚ.* x ℚ.+ z ≡ z
  zero-term = solve-∀

  shift-sum : ∀ ρ a x y f g →
    ρ ℚ.* ((x ℚ.+ y) ℚ.+ ℚ.- a ℚ.* (f ℚ.+ g)) ≡
    ρ ℚ.* (x ℚ.+ ℚ.- a ℚ.* f) ℚ.+ ρ ℚ.* (y ℚ.+ ℚ.- a ℚ.* g)
  shift-sum = solve-∀

  shift-term : ∀ ρ a c q x → ρ ℚ.* (q ℚ.* (c ℚ.* x) ℚ.+ ℚ.- a ℚ.* (q ℚ.* x)) ≡ (ρ ℚ.* (c ℚ.+ ℚ.- a)) ℚ.* q ℚ.* x
  shift-term = solve-∀

  shift-eigen : ∀ ρ a α x → ρ ℚ.* (α ℚ.* x ℚ.+ ℚ.- a ℚ.* x) ≡ ((α ℚ.+ ℚ.- a) ℚ.* ρ) ℚ.* x
  shift-eigen = solve-∀

  shift-zero : ∀ ρ a y → ρ ℚ.* (0ℚ ℚ.* y ℚ.+ ℚ.- a ℚ.* 0ℚ) ≡ 0ℚ
  shift-zero = solve-∀

  move : ∀ x t z → x ℚ.+ (t ℚ.+ z) ≡ (t ℚ.+ x) ℚ.+ z
  move = solve-∀

  -- the inverse of a nonzero difference
  difference-inverse : ∀ {α a} → a ≢ α → ∃ λ ρ → (α ℚ.+ ℚ.- a) ℚ.* ρ ≡ 1ℚ
  difference-inverse {α} {a} ne = 1/ (α ℚ.+ ℚ.- a) , QP.*-inverseʳ (α ℚ.+ ℚ.- a)
    where
    recover : ∀ α a → α ≡ (α ℚ.+ ℚ.- a) ℚ.+ a
    recover = solve-∀
    instance
      nonzero : ℚ.NonZero (α ℚ.+ ℚ.- a)
      nonzero = ≢-nonZero {α ℚ.+ ℚ.- a} (λ z → ne (sym (trans (recover α a) (trans (cong (ℚ._+ a) z) (QP.+-identityˡ a)))))

module _ {A I K : Set} (X : I → (A → ℚ) → A → ℚ) (linear : ∀ m → Linear (X m))
         (w : K → A → ℚ) (c : K → I → ℚ) (eigen : ∀ k m a → X m (w k) a ≡ c k m ℚ.* w k a)
         (α : I → ℚ) (decide : ∀ k → (∀ m → c k m ≡ α m) ⊎ ∃ λ m → c k m ≢ α m)
         where

  Matching : List (ℚ × K) → Set
  Matching = All (λ p → ∀ m → c (proj₂ p) m ≡ α m)

  private
    comb : List (ℚ × K) → A → ℚ
    comb = linearCombination w

    module _ (m : I) (a ρ : ℚ) where
      open Linear (linear m)

      -- ρ (X_m − a)
      shift : (A → ℚ) → A → ℚ
      shift f x = ρ ℚ.* (X m f x ℚ.+ ℚ.- a ℚ.* f x)

      factor : K → ℚ
      factor k = ρ ℚ.* (c k m ℚ.+ ℚ.- a)

      shift-cong : ∀ {f g : A → ℚ} → (∀ x → f x ≡ g x) → ∀ x → shift f x ≡ shift g x
      shift-cong e x = cong₂ (λ y z → ρ ℚ.* (y ℚ.+ ℚ.- a ℚ.* z)) (cong-≗ e x) (e x)

      shift-+ : ∀ f g x → shift (λ y → f y ℚ.+ g y) x ≡ shift f x ℚ.+ shift g x
      shift-+ f g x = trans (cong (λ y → ρ ℚ.* (y ℚ.+ ℚ.- a ℚ.* (f x ℚ.+ g x))) (add f g x))
        (shift-sum ρ a (X m f x) (X m g x) (f x) (g x))

      shift-comb : ∀ l x → shift (comb l) x ≡ comb (weight w factor l) x
      shift-comb [] x = trans
        (cong (λ y → ρ ℚ.* (y ℚ.+ ℚ.- a ℚ.* 0ℚ))
          (trans (cong-≗ {λ _ → 0ℚ} {λ _ → 0ℚ ℚ.* 0ℚ} (λ _ → refl) x) (mul 0ℚ (λ _ → 0ℚ) x)))
        (shift-zero ρ a (X m (λ _ → 0ℚ) x))
      shift-comb ((q , k) ∷ l) x = trans (shift-+ (λ y → q ℚ.* w k y) (comb l) x)
        (cong₂ ℚ._+_
          (trans (cong (λ y → ρ ℚ.* (y ℚ.+ ℚ.- a ℚ.* (q ℚ.* w k x))) (trans (mul q (w k) x) (cong (q ℚ.*_) (eigen k m x))))
            (shift-term ρ a (c k m) q (w k x)))
          (shift-comb l x))

    weight-weight : ∀ φ ψ l x → comb (weight w φ (weight w ψ l)) x ≡ comb (weight w (λ k → φ k ℚ.* ψ k) l) x
    weight-weight φ ψ []            x = refl
    weight-weight φ ψ ((q , k) ∷ l) x =
      cong₂ ℚ._+_ (cong (ℚ._* w k x) (sym (QP.*-assoc (φ k) (ψ k) q))) (weight-weight φ ψ l x)

    weight-one : ∀ l x → comb (weight w (λ _ → 1ℚ) l) x ≡ comb l x
    weight-one l x = trans (combination-scale w 1ℚ l x) (QP.*-identityˡ _)

    module _ (h : A → ℚ) (h-eigen : ∀ m a → X m h a ≡ α m ℚ.* h a) where

      -- `done` collects the matching terms
      go : ∀ l φ done → Matching done → (∀ x → h x ≡ comb done x ℚ.+ comb (weight w φ l) x) →
        ∃ λ l′ → Matching l′ × ∀ x → h x ≡ comb l′ x
      go []            φ done matching e = done , matching , λ x → trans (e x) (QP.+-identityʳ _)
      go ((q , k) ∷ l) φ done matching e = step (decide k)
        where
        step : (∀ m → c k m ≡ α m) ⊎ (∃ λ m → c k m ≢ α m) → ∃ λ l′ → Matching l′ × ∀ x → h x ≡ comb l′ x
        step (inj₁ same) = go l φ ((φ k ℚ.* q , k) ∷ done) (same ∷ matching)
          (λ x → trans (e x) (move (comb done x) (φ k ℚ.* q ℚ.* w k x) (comb (weight w φ l) x)))
        step (inj₂ (m , ne)) = remove (difference-inverse ne)
          where
          a = c k m
          remove : (∃ λ ρ → (α m ℚ.+ ℚ.- a) ℚ.* ρ ≡ 1ℚ) → ∃ λ l′ → Matching l′ × ∀ x → h x ≡ comb l′ x
          remove (ρ , inverse) = go l (λ j → F j ℚ.* φ j) (weight w F done) (AllP.map⁺ matching) (λ x → begin
            h x                                            ≡⟨ fixed x ⟨
            shift m a ρ h x                                ≡⟨ shift-cong m a ρ e x ⟩
            shift m a ρ (λ y → comb done y ℚ.+ comb rest y) x
                                                           ≡⟨ shift-+ m a ρ (comb done) (comb rest) x ⟩
            shift m a ρ (comb done) x ℚ.+ shift m a ρ (comb rest) x
                                                           ≡⟨ cong₂ ℚ._+_ (shift-comb m a ρ done x) (shift-comb m a ρ rest x) ⟩
            comb (weight w F done) x ℚ.+ comb (weight w F rest) x
                                                           ≡⟨ cong (λ z → comb (weight w F done) x ℚ.+ z)
                                                                (trans (zero-term ρ a (φ k ℚ.* q) (w k x) _) (weight-weight F φ l x)) ⟩
            comb (weight w F done) x ℚ.+ comb (weight w (λ j → F j ℚ.* φ j) l) x ∎)
            where
            open ≡-Reasoning
            F : K → ℚ
            F = factor m a ρ
            rest : List (ℚ × K)
            rest = weight w φ ((q , k) ∷ l)
            fixed : ∀ x → shift m a ρ h x ≡ h x
            fixed x = trans (cong (λ y → ρ ℚ.* (y ℚ.+ ℚ.- a ℚ.* h x)) (h-eigen m x))
              (trans (shift-eigen ρ a (α m) (h x)) (trans (cong (ℚ._* h x) inverse) (QP.*-identityˡ (h x))))

  project : ∀ (h : A → ℚ) → (∀ m a → X m h a ≡ α m ℚ.* h a) → Spanned w h →
    ∃ λ l → Matching l × ∀ a → h a ≡ linearCombination w l a
  project h h-eigen (l , e) = go h h-eigen l (λ _ → 1ℚ) [] [] (λ x →
    trans (e x) (sym (trans (QP.+-identityˡ _) (weight-one l x))))
