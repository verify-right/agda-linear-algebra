{-# OPTIONS --safe --without-K #-}
-- Block-diagonal matrices.
--
-- `bd P Q` = [[P, 0], [0, Q]] (`vcat (hcat P 0) (hcat 0 Q)`) satisfies
--   bd P Q · vcat X Y ≋ vcat (P·X) (Q·Y),   bd P′ Q′ · bd P Q ≋ bd (P′·P) (Q′·Q),   bd I I ≋ I,
-- so bd P Q is invertible when P and Q are (`bd-invertible`). Acting by bd I U on [G ; A] changes
-- only the A part: this is how a presentation A is replaced by an equivalent one beneath extra rows G.
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.7.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.BlockDiagonal {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; semiring; refl; sym; trans; +-cong; +-identityʳ; +-identityˡ; zeroʳ; zeroˡ)
open import Matrix.Base semiring using (Matrix; sum-cong-≋; sum-zero; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-identityˡ; ·-identityʳ; ·-cong; I)
open import Matrix.BlockCat semiring
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong)
open import Freyd.RingBridge R using (zero-·)
open import Matrix.Equivalence R using (Invertible)
open import Matrix.IdentityBlocks semiring using (I-ll; I-rr; I-lr; I-rl)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)

private
  Zm : ∀ {m n} → Matrix m n
  Zm _ _ = 0#

  zl : ∀ {m k n} (X : Matrix k n) → (Zm {m} {k} · X) ≋ Zm
  zl = zero-·

  zr : ∀ {m k n} (X : Matrix m k) → (X · Zm {k} {n}) ≋ Zm
  zr {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

  ⊞-zeroʳ : ∀ {m n} (X : Matrix m n) → (X ⊞ Zm) ≋ X
  ⊞-zeroʳ X i j = +-identityʳ _

  ⊞-zeroˡ : ∀ {m n} (X : Matrix m n) → (Zm ⊞ X) ≋ X
  ⊞-zeroˡ X i j = +-identityˡ _

bd : ∀ {k m} → Matrix k k → Matrix m m → Matrix (k ℕ.+ m) (k ℕ.+ m)
bd {k} {m} P Q = vcat (hcat P (Zm {k} {m})) (hcat (Zm {m} {k}) Q)

bd-vcat : ∀ {k m n} (P : Matrix k k) (Q : Matrix m m) (X : Matrix k n) (Y : Matrix m n) →
  (bd P Q · vcat X Y) ≋ vcat (P · X) (Q · Y)
bd-vcat {k} {m} {n} P Q X Y = ≋-trans (vcat-· (hcat P Zm) (hcat Zm Q) (vcat X Y)) (vcat-cong top bottom)
  where
  top : (hcat P (Zm {k} {m}) · vcat X Y) ≋ (P · X)
  top = ≋-trans (hcat-vcat P Zm X Y) (≋-trans (⊞-cong {A = P · X} {A′ = P · X} ≋-refl (zl Y)) (⊞-zeroʳ _))
  bottom : (hcat (Zm {m} {k}) Q · vcat X Y) ≋ (Q · Y)
  bottom = ≋-trans (hcat-vcat Zm Q X Y) (≋-trans (⊞-cong {B = Q · Y} {B′ = Q · Y} (zl X) ≋-refl) (⊞-zeroˡ _))

bd-cong : ∀ {k m} {P P′ : Matrix k k} {Q Q′ : Matrix m m} → P ≋ P′ → Q ≋ Q′ → bd P Q ≋ bd P′ Q′
bd-cong {k} {m} {P} {P′} {Q} {Q′} e f = vcat-cong (hcat-cong e (≋-refl {A = Zm {k} {m}})) (hcat-cong (≋-refl {A = Zm {m} {k}}) f)

bd-bd : ∀ {k m} (P′ P : Matrix k k) (Q′ Q : Matrix m m) → (bd P′ Q′ · bd P Q) ≋ bd (P′ · P) (Q′ · Q)
bd-bd {k} {m} P′ P Q′ Q = ≋-trans (bd-vcat P′ Q′ (hcat P Zm) (hcat Zm Q)) (vcat-cong top bottom)
  where
  top : (P′ · hcat P (Zm {k} {m})) ≋ hcat (P′ · P) (Zm {k} {m})
  top = ≋-trans (·-hcat P′ P Zm) (hcat-cong {A = P′ · P} {A′ = P′ · P} ≋-refl (zr P′))
  bottom : (Q′ · hcat (Zm {m} {k}) Q) ≋ hcat (Zm {m} {k}) (Q′ · Q)
  bottom = ≋-trans (·-hcat Q′ Zm Q) (hcat-cong {B = Q′ · Q} {B′ = Q′ · Q} (zr Q′) ≋-refl)

bd-I : ∀ {k m} → bd (I {k}) (I {m}) ≋ I
bd-I {k} {m} i j = fin-cases k m (λ i → bd (I {k}) (I {m}) i j ≈ I {k ℕ.+ m} i j)
  (λ a → fin-cases k m (λ j → bd (I {k}) (I {m}) (a ↑ˡ m) j ≈ I {k ℕ.+ m} (a ↑ˡ m) j)
    (λ b → LL a b) (λ y → LR a y) j)
  (λ x → fin-cases k m (λ j → bd (I {k}) (I {m}) (k ↑ʳ x) j ≈ I {k ℕ.+ m} (k ↑ʳ x) j)
    (λ b → RL x b) (λ y → RR x y) j) i
  where
  LL : ∀ a b → bd (I {k}) (I {m}) (a ↑ˡ m) (b ↑ˡ m) ≈ I (a ↑ˡ m) (b ↑ˡ m)
  LL a b rewrite vcat-↑ˡ (hcat I (Zm {k} {m})) (hcat (Zm {m} {k}) I) a (b ↑ˡ m) | hcat-↑ˡ (I {k}) (Zm {k} {m}) a b = sym (I-ll m a b)
  LR : ∀ a y → bd (I {k}) (I {m}) (a ↑ˡ m) (k ↑ʳ y) ≈ I (a ↑ˡ m) (k ↑ʳ y)
  LR a y rewrite vcat-↑ˡ (hcat I (Zm {k} {m})) (hcat (Zm {m} {k}) I) a (k ↑ʳ y) | hcat-↑ʳ (I {k}) (Zm {k} {m}) a y = sym (I-lr m a y)
  RL : ∀ x b → bd (I {k}) (I {m}) (k ↑ʳ x) (b ↑ˡ m) ≈ I (k ↑ʳ x) (b ↑ˡ m)
  RL x b rewrite vcat-↑ʳ (hcat I (Zm {k} {m})) (hcat (Zm {m} {k}) I) x (b ↑ˡ m) | hcat-↑ˡ (Zm {m} {k}) (I {m}) x b = sym (I-rl m b x)
  RR : ∀ x y → bd (I {k}) (I {m}) (k ↑ʳ x) (k ↑ʳ y) ≈ I (k ↑ʳ x) (k ↑ʳ y)
  RR x y rewrite vcat-↑ʳ (hcat I (Zm {k} {m})) (hcat (Zm {m} {k}) I) x (k ↑ʳ y) | hcat-↑ʳ (Zm {m} {k}) (I {m}) x y = sym (I-rr k x y)

bd-invertible : ∀ {k m} {P : Matrix k k} {Q : Matrix m m} → Invertible P → Invertible Q → Invertible (bd P Q)
bd-invertible {k} {m} {P = P} {Q} p q = record
  { inverse = bd P⁻ Q⁻
  ; left = ≋-trans (bd-bd P⁻ P Q⁻ Q) (≋-trans (bd-cong (Invertible.left p) (Invertible.left q)) (bd-I {k} {m}))
  ; right = ≋-trans (bd-bd P P⁻ Q Q⁻) (≋-trans (bd-cong (Invertible.right p) (Invertible.right q)) (bd-I {k} {m}))
  }
  where
  P⁻ = Invertible.inverse p
  Q⁻ = Invertible.inverse q
