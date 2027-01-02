{-# OPTIONS --safe --without-K #-}
-- N_(t·(e+1))(h x) = Res(π, h)^t over any field A, for π = Π_{i ≤ e} (X − φⁱ x), φ y = y^Q, and h fixed by φ.
--   * `norm-res`: the resultant is taken over A (`FiniteFieldResultantNorm.norm-res`, restated through φ);
--   * `Base.norm-res-hom`: π and h have coefficients in a ring R with a homomorphism ι : R → A whose values are
--     fixed by φ, and the right-hand side is ι (Res_R(π, h))^t (`Matrix.ResultantHom.res-hom`).
-- The hypotheses mention only the field operations, φ and its iterates `it`, not a power structure.
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Data.Product.Base using (Σ)
open import Data.Nat.Base using (ℕ; zero; suc; _*_; _^_)
module LinearAlgebra.FiniteFieldNormResultantBase {A : Set}
  {_⊕_ _⊗_ : A → A → A} {⊖_ : A → A} {𝟘 𝟙 : A}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → Σ A λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.List.Base using (List; []; _∷_; foldr; replicate; tabulate; map)
open import Data.List.Properties using (tabulate-cong)
open import Data.List.Relation.Unary.All as All using (All)
import Data.Fin.Base as F
open import Algebra.Bundles using (CommutativeRing)
open CommutativeRing (record { isCommutativeRing = isField }) using (commutativeSemiring; *-identityʳ)
open import Algebra.Properties.CommutativeSemiring.Exp commutativeSemiring using (^-assocʳ) renaming (_^_ to _^ᴬ_)
open import Algebra.Polynomial.Base isField using (Poly; eval; _≈ₚ_; ≈-trans)
open import Matrix.ResultantRoot isField using (linProd)
import Matrix.Resultant as Resultant
import Matrix.ResultantHom as ResultantHom
import LinearAlgebra.FiniteFieldResultantNorm isField inverse nontrivial as RN
open import LinearAlgebra.FiniteFieldNormResultantStatement isField inverse nontrivial using (NormRes)
open import LinearAlgebra.FiniteFieldTowerPowers using (module Powers)

module _ (Q q₀ : ℕ) (Q≡ : Q ≡ suc q₀) (φ : A → A) (φ≡ : ∀ y → φ y ≡ foldr _⊗_ 𝟙 (replicate Q y))
  (φ-+ : ∀ a b → φ (a ⊕ b) ≡ φ a ⊕ φ b)
  (it : ℕ → A → A) (it-0 : ∀ y → it 0 y ≡ y) (it-s : ∀ k y → it (suc k) y ≡ φ (it k y)) where

  private
    ^φ : ∀ y → y ^ᴬ suc q₀ ≡ φ y
    ^φ y = trans (cong (y ^ᴬ_) (sym Q≡)) (trans (sym (Powers.pow≡^ isField Q y)) (sym (φ≡ y)))

    fa : ∀ a b → (a ⊕ b) ^ᴬ suc q₀ ≡ (a ^ᴬ suc q₀) ⊕ (b ^ᴬ suc q₀)
    fa a b = trans (^φ _) (trans (φ-+ a b) (cong₂ _⊕_ (sym (^φ a)) (sym (^φ b))))

    it-φ : ∀ k y → it k (φ y) ≡ it (suc k) y
    it-φ zero y = trans (it-0 _) (trans (cong φ (sym (it-0 y))) (sym (it-s 0 y)))
    it-φ (suc k) y = trans (it-s k _) (trans (cong φ (it-φ k y)) (sym (it-s (suc k) y)))

    ^it : ∀ k y → y ^ᴬ (suc q₀ ^ k) ≡ it k y
    ^it zero y = trans (*-identityʳ y) (sym (it-0 y))
    ^it (suc k) y = trans (sym (^-assocʳ y (suc q₀) (suc q₀ ^ k)))
      (trans (^it k (y ^ᴬ suc q₀)) (trans (cong (it k) (^φ y)) (it-φ k y)))

    conj-tab : ∀ k y → RN.conj q₀ fa k y ≡ tabulate {n = k} (λ i → it (F.toℕ i) y)
    conj-tab zero y = refl
    conj-tab (suc k) y = cong₂ _∷_ (sym (it-0 y)) (trans (conj-tab k (y ^ᴬ suc q₀))
      (tabulate-cong (λ i → trans (cong (it (F.toℕ i)) (^φ y)) (it-φ (F.toℕ i) y))))

  norm-res : ∀ e x (c : ℕ → A) (π : Poly) → Resultant.monic isField e c ≈ₚ π →
    π ≈ₚ linProd (tabulate {n = suc e} (λ i → it (F.toℕ i) x)) → it (suc e) x ≡ x →
    ∀ h → All (λ a → φ a ≡ a) h → NormRes q₀ e (eval h x) (Resultant.res isField e c h)
  norm-res e x c π m v per h fx = RN.norm-res q₀ fa e x {g = c}
    (≈-trans m (subst (λ l → π ≈ₚ linProd l) (sym (conj-tab (suc e) x)) v))
    (trans (^it (suc e) x) per) h (All.map (λ {a} z → trans (^φ a) z) fx)

  -- The same with the resultant taken over a ring R, for a homomorphism ι : R → A: π and h have coefficients in R.
  -- The conclusion contains no determinant over A.
  module Base {R : Set} {_⊕′_ _⊗′_ : R → R → R} {⊖′_ : R → R} {𝟘′ 𝟙′ : R}
    (isRing : IsCommutativeRing _≡_ _⊕′_ _⊗′_ ⊖′_ 𝟘′ 𝟙′) (ι : R → A) (ι-0 : ι 𝟘′ ≡ 𝟘) (ι-1 : ι 𝟙′ ≡ 𝟙)
    (ι-+ : ∀ a b → ι (a ⊕′ b) ≡ ι a ⊕ ι b) (ι-* : ∀ a b → ι (a ⊗′ b) ≡ ι a ⊗ ι b) (ι-neg : ∀ a → ι (⊖′ a) ≡ ⊖ ι a)
    (ι-fixed : ∀ a → φ (ι a) ≡ ι a) where

    private
      fixed : ∀ h → All (λ a → φ a ≡ a) (map ι h)
      fixed [] = All.[]
      fixed (a ∷ h) = ι-fixed a All.∷ fixed h

    norm-res-hom : ∀ e x (b : ℕ → R) (c : ℕ → A) → (∀ k → ι (b k) ≡ c k) → (π : Poly) →
      Resultant.monic isField e c ≈ₚ π → π ≈ₚ linProd (tabulate {n = suc e} (λ i → it (F.toℕ i) x)) →
      it (suc e) x ≡ x → ∀ h h′ → map ι h ≡ h′ → NormRes q₀ e (eval h′ x) (ι (Resultant.res isRing e b h))
    norm-res-hom e x b c bc π m v per h h′ refl t = trans (norm-res e x c π m v per (map ι h) (fixed h) t)
      (cong (_^ᴬ t) (sym (ResultantHom.res-hom isRing isField ι ι-0 ι-1 ι-+ ι-* ι-neg e b c bc h)))
