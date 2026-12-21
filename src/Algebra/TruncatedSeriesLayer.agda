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
aug-⇒ k {M = M} {w = w} c =
  let z₁ , z₂ , e = cong-hcat⇒ c
  in z₂ , z₁ , λ i j → trans (e i j)
    (trans (+-cong refl (scal-mul k z₂ i j))
      (solve 3 (λ a b d → (a :+ b) :+ d := (a :+ d) :+ b) refl (w i j) ((M · z₁) i j) ((Xpow k ◇ z₂) i j)))

aug-⇐ : ∀ k {m l} {M : Matrix m l} {v w} → AugCong k M v w → Cong (aug k M) v w
aug-⇐ k {M = M} {v} {w} (u , z , p) = cong-hcat⇐ z u λ i j → trans (p i j)
  (trans (solve 3 (λ a d b → (a :+ d) :+ b := (a :+ b) :+ d) refl (w i j) ((Xpow k ◇ u) i j) ((M · z) i j)) (+-cong refl (sym (scal-mul k u i j))))

open import Algebra.TruncatedSeriesMap K zero? inv n using (cong-map)

-- A map Φ with Φ·M₁ = M₂·Ψ preserves congruence modulo [M | Xᵏ I].
pres-aug : ∀ k {m₁ l₁ m₂ l₂} (M₁ : Matrix m₁ l₁) (M₂ : Matrix m₂ l₂) (Φ : Matrix m₂ m₁) (Ψ : Matrix l₂ l₁) →
  Φ · M₁ ≋ M₂ · Ψ → ∀ {v w} → Cong (aug k M₁) v w → Cong (aug k M₂) (Φ · v) (Φ · w)
pres-aug k M₁ M₂ Φ Ψ e {v} {w} c = aug-⇐ k (Φ · u , cong-resp {M = M₂} {M′ = M₂} refl′ refl′ step (cong-map M₁ M₂ Φ Ψ e c₁))
  where
  witness = aug-⇒ k c
  u = proj₁ witness
  c₁ = proj₂ witness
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
lift-exact k MB MC Φ Θ surj exact v (u , c) =
  a , b′ , cong-≋ˡ {M = MB} (λ i j → sym (cancel i j)) (cong-add {M = MB} ca t)
  where
  preimage = surj u
  b′ = proj₁ preimage
  cu = proj₂ preimage
  t : Col _
  t = Xpow k ◇ b′
  b₀ : Col _
  b₀ = v ⊞ negc t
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
  lifted = exact b₀ c4
  a = proj₁ lifted
  ca = proj₂ lifted
  cancel : ∀ i j → v i j ≈ ((v ⊞ negc (Xpow k ◇ b′)) ⊞ Xpow k ◇ b′) i j
  cancel i j = solve 2 (λ x y → x := (x :+ (:- con (+ 1)) :* y) :+ y) refl (v i j) ((Xpow k ◇ b′) i j)

------------------------------------------------------------------------
-- The layer inequality  ℓₖ(B) ≤ ℓₖ(A) + ℓₖ(C).

import Matrix.Base (CommutativeRing.semiring K) as KB
import Matrix.ExactBound K zero? inv nz1 as EB
open import Algebra.TruncatedSeriesLength K zero? inv n using (length; to-index; coord; coord-+; coord-⇒)
open import Algebra.TruncatedSeriesMap K zero? inv n using
  (coordF; coordF-⇒; coordF-⇐; coordF-onto; sumᴷ; sumᴷ-cong; map-expand′; Fmat)
open CommutativeRing K using () renaming (Carrier to Scalar; _≈_ to _≈ᴷ_; _+_ to _+ᴷ_; 0# to 0ᴷ; refl to reflᴷ; trans to transᴷ; sym to symᴷ; +-cong to +ᴷ-cong)
open import Ring.IntegerSolver K using () renaming (solve to solveᴷ; _:=_ to _:=ᴷ_; _:+_ to _:+ᴷ_; :-_ to :-ᴷ_)

-- the recursion `sumᴷ` agrees with the library sum over Fin
sumᴷ≈sum : ∀ s (f : Fin s → Scalar) → sumᴷ s f ≈ᴷ KB.sum {s} f
sumᴷ≈sum ℕ.zero f = reflᴷ
sumᴷ≈sum (ℕ.suc s) f = +ᴷ-cong reflᴷ (sumᴷ≈sum s (λ i → f (Fin.suc i)))

-- the zero column has zero coordinates: c + c = c forces c = 0
coordF-O : ∀ {m l} (M : Matrix m l) t → coordF M O t ≈ᴷ 0ᴷ
coordF-O M t = transᴷ (solveᴷ 1 (λ x → x :=ᴷ (x :+ᴷ x) :+ᴷ (:-ᴷ x)) reflᴷ c₀)
  (transᴷ (+ᴷ-cong cc reflᴷ) (CommutativeRing.-‿inverseʳ K c₀))
  where
  j = to-index M t
  c₀ : Scalar
  c₀ = coord M O j
  cc : (c₀ +ᴷ c₀) ≈ᴷ c₀
  cc = transᴷ (symᴷ (coord-+ M O O j)) (coord-⇒ M {O ⊞ O} {O} (cong-≋ M {v = O ⊞ O} {w = O} (λ i l → +-identityˡ _)) j)

-- A short exact sequence of presented modules Q(MA) →Φ Q(MB) →Θ Q(MC): Φ and Θ are induced by matrices
-- (Φ·MA = MB·Ψ₁, Θ·MB = MC·Ψ₂), Θ is onto, and ker Θ ⊆ im Φ. Then the K-dimensions of the quotients mod Xᵏ satisfy
--   dim B/XᵏB ≤ dim A/XᵏA + dim C/XᵏC.
-- This is the layer bound of `Arithmetic.ExactSequenceSandwich`, here proved from the module-level hypotheses.
module _ {mA lA mB lB mC lC} (MA : Matrix mA lA) (MB : Matrix mB lB) (MC : Matrix mC lC)
  (Φ : Matrix mB mA) (Θ : Matrix mC mB) (Ψ₁ : Matrix lB lA) (Ψ₂ : Matrix lC lB)
  (e₁ : Φ · MA ≋ MB · Ψ₁) (e₂ : Θ · MB ≋ MC · Ψ₂)
  (surj : ∀ (c : Col mC) → ∃ λ (b : Col mB) → Cong MC c (Θ · b))
  (exact : ∀ (b : Col mB) → Cong MC (Θ · b) O → ∃ λ (a : Col mA) → Cong MB b (Φ · a))
  (k : ℕ) where

  private
    F : Fin (length (aug k MA)) → Fin (length (aug k MB)) → Scalar
    F = Fmat (aug k MA) (aug k MB) Φ
    G : Fin (length (aug k MB)) → Fin (length (aug k MC)) → Scalar
    G = Fmat (aug k MB) (aug k MC) Θ

    exactFG : EB.Exact F G
    exactFG x ann = w , eq
      where
      witness = coordF-onto (aug k MB) x
      v = proj₁ witness
      hv = proj₂ witness
      toC : ∀ t → coordF (aug k MC) (Θ · v) t ≈ᴷ coordF (aug k MC) O t
      toC t = transᴷ (map-expand′ (aug k MB) (aug k MC) Θ (pres-aug k MB MC Θ Ψ₂ e₂) v t)
        (transᴷ (sumᴷ-cong _ (λ s → CommutativeRing.*-cong K (hv s) reflᴷ))
          (transᴷ (sumᴷ≈sum _ (λ s → CommutativeRing._*_ K (x s) (G s t)))
            (transᴷ (ann t) (symᴷ (coordF-O (aug k MC) t)))))
      cv : Cong (aug k MC) (Θ · v) O
      cv = coordF-⇐ (aug k MC) toC
      lifted = lift-exact k MB MC Φ Θ surj exact v (aug-⇒ k cv)
      a = proj₁ lifted
      cb : Cong (aug k MB) v (Φ · a)
      cb = aug-⇐ k (proj₂ lifted)
      w : Fin (length (aug k MA)) → Scalar
      w = coordF (aug k MA) a
      eq : ∀ i → x i ≈ᴷ KB.sum {length (aug k MA)} (λ s → CommutativeRing._*_ K (w s) (F s i))
      eq i = transᴷ (symᴷ (hv i)) (transᴷ (coordF-⇒ (aug k MB) cb i)
        (transᴷ (map-expand′ (aug k MA) (aug k MB) Φ (pres-aug k MA MB Φ Ψ₁ e₁) a i)
          (sumᴷ≈sum _ (λ s → CommutativeRing._*_ K (w s) (F s i)))))

  layer : length (aug k MB) ℕ.≤ length (aug k MA) ℕ.+ length (aug k MC)
  layer = EB.exact-bound F G exactFG
