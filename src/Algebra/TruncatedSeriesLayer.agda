{-# OPTIONS --safe --without-K #-}
-- Presentation of M / Xᵏ M over R = K[X]/(Xⁿ): the quotient Rᵐ / (im M + Xᵏ Rᵐ) is presented by the rectangular matrix
-- [M | Xᵏ·I]. Congruence modulo it is `AugCong`: v ≡ w + Xᵏ·u modulo M for some column u (`aug-⇒`, `aug-⇐`).
-- A map Φ with Φ·M₁ = M₂·Ψ preserves it (`pres-aug`).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Ch. III §4 (tensor product M ⊗ R/(Xᵏ), right exactness).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (∃; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.TruncatedSeriesLayer {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K)))
  (n : ℕ) where

open import Data.Fin.Base using (Fin)
import Data.Fin.Base as Fin
open import Algebra.TruncatedSeriesSmith K zero? inv n using (R)
open import Polynomial.ListTruncated K using (Xpow)
open CommutativeRing R
open import Matrix.Base semiring
open import Matrix.QuotientRelation R
open import Matrix.QuotientAlgebra R
open import Data.Integer.Base using (+_)
open import Ring.IntegerSolver R using (solve; _:=_; _:*_; _:+_; :-_; con)
open import Matrix.ColumnConcat R using (hcat; cong-hcat⇒; cong-hcat⇐)

-- Xᵏ·I
scalk : ∀ k {m} → Matrix m m
scalk k i j = Xpow k * I i j

aug : ∀ k {m l} → Matrix m l → Matrix m (l ℕ.+ m)
aug k M = hcat M (scalk k)

scal-mul : ∀ k {m} (z : Col m) → scalk k · z ≋ Xpow k ◇ z
scal-mul k {m} z i j = trans (sum-cong-≋ {m} (λ l →
    solve 3 (λ x y w → (x :* y) :* w := y :* (x :* w)) refl (Xpow k) (I i l) (z l j)))
  (delta-left i (λ l → Xpow k * z l j))

-- v ≡ w modulo [M | Xᵏ I]  iff  v ≡ w + Xᵏ·u modulo M for some u
AugCong : ∀ k {m l} → Matrix m l → Col m → Col m → Set _
AugCong k M v w = ∃ λ u → Cong M v (w ⊞ Xpow k ◇ u)

aug-⇒ : ∀ k {m l} {M : Matrix m l} {v w} → Cong (aug k M) v w → AugCong k M v w
aug-⇒ k {M = M} {v} {w} c with cong-hcat⇒ c
... | z₁ , z₂ , e = z₂ , z₁ , λ i j → trans (e i j)
  (trans (+-cong refl (scal-mul k z₂ i j))
    (solve 3 (λ a b d → (a :+ b) :+ d := (a :+ d) :+ b) refl (w i j) ((M · z₁) i j) ((Xpow k ◇ z₂) i j)))

aug-⇐ : ∀ k {m l} {M : Matrix m l} {v w} → AugCong k M v w → Cong (aug k M) v w
aug-⇐ k {M = M} {v} {w} (u , z , p) = cong-hcat⇐ z u λ i j → trans (p i j)
  (trans (solve 3 (λ a d b → (a :+ d) :+ b := (a :+ b) :+ d) refl (w i j) ((Xpow k ◇ u) i j) ((M · z) i j)) (+-cong refl (sym (scal-mul k u i j))))

open import Algebra.TruncatedSeriesMap K zero? inv n using (cong-map)

-- A map Φ with Φ·M₁ = M₂·Ψ preserves congruence modulo [M | Xᵏ I].
pres-aug : ∀ k {m₁ l₁ m₂ l₂} (M₁ : Matrix m₁ l₁) (M₂ : Matrix m₂ l₂) (Φ : Matrix m₂ m₁) (Ψ : Matrix l₂ l₁) →
  Φ · M₁ ≋ M₂ · Ψ → ∀ {v w} → Cong (aug k M₁) v w → Cong (aug k M₂) (Φ · v) (Φ · w)
pres-aug k M₁ M₂ Φ Ψ e {v} {w} c with aug-⇒ k c
... | u , c₁ = aug-⇐ k (Φ · u , cong-resp {M = M₂} {M′ = M₂} refl′ refl′ step (cong-map M₁ M₂ Φ Ψ e c₁))
  where
  refl′ : ∀ {a b} {A : Matrix a b} → A ≋ A
  refl′ _ _ = refl
  step : Φ · (w ⊞ Xpow k ◇ u) ≋ Φ · w ⊞ Xpow k ◇ (Φ · u)
  step i j = trans (·-distribˡ Φ w (Xpow k ◇ u) i j) (+-cong refl (mul-◇ Φ (Xpow k) u i j))

-- Exactness modulo Xᵏ. Θ surjective and ker Θ ⊆ im Φ (up to congruence) give: if Θ·v ≡ 0 modulo [MC | Xᵏ I] then v ≡ Φ·a
-- modulo [MB | Xᵏ I]. Proof: Θ·v ≡ Xᵏ·u modulo MC; lift u ≡ Θ·b′; then v − Xᵏ·b′ lies in ker Θ, hence in im Φ.
lift-exact : ∀ k {mA mB mC lB lC} (MB : Matrix mB lB) (MC : Matrix mC lC) (Φ : Matrix mB mA) (Θ : Matrix mC mB) →
  (∀ (c : Col mC) → ∃ λ (b : Col mB) → Cong MC c (Θ · b)) →
  (∀ (b : Col mB) → Cong MC (Θ · b) O → ∃ λ (a : Col mA) → Cong MB b (Φ · a)) →
  ∀ (v : Col mB) → AugCong k MC (Θ · v) O → ∃ λ (a : Col mA) → AugCong k MB v (Φ · a)
lift-exact k MB MC Φ Θ surj exact v (u , c) with surj u
... | b′ , cu with exact b₀ c4
  where
  t : Col _
  t = Xpow k ◇ b′
  b₀ : Col _
  b₀ = v ⊞ negc t
  refl′ : ∀ {a b} {A : Matrix a b} → A ≋ A
  refl′ _ _ = refl
  c1 : Cong MC (Θ · v) (Xpow k ◇ u)
  c1 = cong-≋ʳ {M = MC} (λ i j → +-identityˡ _) c
  Θt : Θ · t ≋ Xpow k ◇ (Θ · b′)
  Θt = mul-◇ Θ (Xpow k) b′
  c3 : Cong MC (Θ · v) (Θ · t)
  c3 = cong-trans {M = MC} c1 (cong-≋ʳ {M = MC} (λ i j → sym (Θt i j)) (cong-◇ {M = MC} (Xpow k) cu))
  split : Θ · b₀ ≋ Θ · v ⊞ negc (Θ · t)
  split i j = trans (·-distribˡ Θ v (negc t) i j) (+-cong refl (mul-◇ Θ (- 1#) t i j))
  c4 : Cong MC (Θ · b₀) O
  c4 = cong-≋ˡ {M = MC} (λ i j → sym (split i j))
         (cong-trans {M = MC} (cong-add {M = MC} c3 (negc (Θ · t))) (cong-neg-inverse MC (Θ · t)))
... | a , ca = a , b′ , cong-≋ˡ {M = MB} (λ i j → sym (cancel i j)) (cong-add {M = MB} ca (Xpow k ◇ b′))
  where
  refl′ : ∀ {a b} {A : Matrix a b} → A ≋ A
  refl′ _ _ = refl
  cancel : ∀ i j → v i j ≈ ((v ⊞ negc (Xpow k ◇ b′)) ⊞ Xpow k ◇ b′) i j
  cancel i j = solve 2 (λ x y → x := (x :+ (:- con (+ 1)) :* y) :+ y) refl (v i j) ((Xpow k ◇ b′) i j)
