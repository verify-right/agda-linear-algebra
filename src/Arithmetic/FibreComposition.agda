{-# OPTIONS --safe --without-K #-}
-- Fibre counts of a composite.  If every fibre of B has rb classes modulo Q and the fibre of A over B·X has
-- ra classes, then the fibre of A·B over X has at most ra·rb classes:
-- the class of Y ↦ (class of B·Y in the A-fibre, class of Y in the B-fibre of a chosen representative) is injective.
open import Data.Integer.Base using (ℤ; +_; _+_; _*_; -_)
module Arithmetic.FibreComposition (Q : ℤ) where

open import Data.Nat.Base as N using (ℕ; _≤_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; combine)
open import Data.Fin.Properties using (combine-injective; injective⇒≤; _≟_; any?)
open import Data.Product.Base using (∃; _,_; _×_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
import Data.Integer.Properties as Z
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Arithmetic.ModularFibre Q
open import Arithmetic.MatrixFibre Q using (Classes; Fibre)
open import Data.Integer.Tactic.RingSolver using (solve-∀)

≈-refl : ∀ {m n} {X : Matrix m n} → X ≈ X
≈-refl {X = X} = O , λ i j → sym (trans (cong (λ t → X i j + t) (Z.*-zeroʳ Q)) (Z.+-identityʳ _))

≈-sym : ∀ {m n} {X Y : Matrix m n} → X ≈ Y → Y ≈ X
≈-sym {X = X} {Y} (Z , e) = (λ i j → - Z i j) , λ i j → sym (trans (cong (λ t → t + Q * - Z i j) (e i j)) (neg-cancel (Y i j) Q (Z i j)))
  where
  neg-cancel : ∀ y d z → (y + d * z) + d * (- z) ≡ y
  neg-cancel = solve-∀

≡⇒≈ : ∀ {m n} {X Y : Matrix m n} → X ≡ Y → X ≈ Y
≡⇒≈ refl = ≈-refl

≈-trans : ∀ {m n} {X Y W : Matrix m n} → X ≈ Y → Y ≈ W → X ≈ W
≈-trans {X = X} {Y} {W} (Z₁ , e₁) (Z₂ , e₂) = (λ i j → Z₁ i j + Z₂ i j) , λ i j →
  trans (e₁ i j) (trans (cong (λ t → t + Q * Z₁ i j) (e₂ i j)) (comb (W i j) Q (Z₂ i j) (Z₁ i j)))
  where
  comb : ∀ w d a b → (w + d * a) + d * b ≡ w + d * (b + a)
  comb = solve-∀

module Count {m n l ra rb r} (A : Matrix m n) (B : Matrix n l) (X : Matrix l 1)
  (FA : Fibre A (B · X) ra) (FB : ∀ Y → Fibre B Y rb) (FAB : Fibre (A · B) X r) where
  private
    module FA = Classes FA
    module FAB = Classes FAB
    Y : Fin r → Matrix l 1
    Y = FAB.input

    -- A·(B·Yᵢ) ≈ A·(B·X), so B·Yᵢ lies in a class of the A-fibre.
    inA : ∀ i → A · (B · Y i) ≈ A · (B · X)
    inA i = replace (·-assoc A B (Y i)) (·-assoc A B X) (FAB.sound i)

    a : Fin r → Fin ra
    a i = proj₁ (FA.covers (B · Y i) (inA i))

    ab : ∀ i → B · Y i ≈ FA.input (a i)
    ab i = proj₂ (FA.covers (B · Y i) (inA i))

    same : ∀ i j → a i ≡ a j → B · Y i ≈ B · Y j
    same i j e = ≈-trans {X = B · Y i} {Y = FA.input (a i)} {W = B · Y j} (ab i)
      (≈-trans {X = FA.input (a i)} {Y = FA.input (a j)} {W = B · Y j} (≡⇒≈ (cong FA.input e)) (≈-sym (ab j)))

    -- Position of Yᵢ in the B-fibre of the first representative Yⱼ with the same A-class.
    G : ∀ c → Dec (∃ λ j → a j ≡ c) → ∀ i → a i ≡ c → Fin rb
    G c (yes (j , aj)) i e = proj₁ (Classes.covers (FB (Y j)) (Y i) (same i j (trans e (sym aj))))
    G c (no ¬j) i e = ⊥-elim (¬j (i , e))

    search : ∀ c → Dec (∃ λ j → a j ≡ c)
    search c = any? (λ j → a j ≟ c)

    inj-G : ∀ c s i i′ (e : a i ≡ c) (e′ : a i′ ≡ c) → G c s i e ≡ G c s i′ e′ → i ≡ i′
    inj-G c (no ¬j) i i′ e e′ _ = ⊥-elim (¬j (i , e))
    inj-G c (yes (j , aj)) i i′ e e′ h = FAB.unique i i′
      (≈-trans {X = Y i} {Y = FBj.input (G c (yes (j , aj)) i e)} {W = Y i′} (proj₂ (FBj.covers (Y i) pi))
        (≈-trans {X = FBj.input (G c (yes (j , aj)) i e)} {Y = FBj.input (G c (yes (j , aj)) i′ e′)} {W = Y i′}
          (≡⇒≈ (cong FBj.input h)) (≈-sym (proj₂ (FBj.covers (Y i′) pi′)))))
      where
      module FBj = Classes (FB (Y j))
      FBj = FB (Y j)
      pi = same i j (trans e (sym aj))
      pi′ = same i′ j (trans e′ (sym aj))

    ψ : Fin r → Fin (ra N.* rb)
    ψ i = combine (a i) (G (a i) (search (a i)) i refl)

    inj-G′ : ∀ c c′ → c ≡ c′ → ∀ i i′ (e : a i ≡ c) (e′ : a i′ ≡ c′) →
      G c (search c) i e ≡ G c′ (search c′) i′ e′ → i ≡ i′
    inj-G′ c .c refl i i′ e e′ = inj-G c (search c) i i′ e e′

    ψ-inj : ∀ {i i′} → ψ i ≡ ψ i′ → i ≡ i′
    ψ-inj {i} {i′} h with combine-injective (a i) _ (a i′) _ h
    ... | ea , eg = inj-G′ (a i) (a i′) ea i i′ refl refl eg

  -- The A·B-fibre has at most ra·rb classes.
  count-≤ : r ≤ ra N.* rb
  count-≤ = injective⇒≤ ψ-inj

-- Comparing two systems of class representatives.
module Compare {n r r′} {P P′ : Matrix n 1 → Set} (C : Classes P r) (C′ : Classes P′ r′) (⊆ : ∀ Y → P Y → P′ Y) where
  private
    module C = Classes C
    module C′ = Classes C′

    pos : Fin r → Fin r′
    pos i = proj₁ (C′.covers (C.input i) (⊆ _ (C.sound i)))

    pos-inj : ∀ {i j} → pos i ≡ pos j → i ≡ j
    pos-inj {i} {j} h = C.unique i j
      (≈-trans {X = C.input i} {Y = C′.input (pos i)} {W = C.input j}
        (proj₂ (C′.covers (C.input i) (⊆ _ (C.sound i))))
        (≈-trans {X = C′.input (pos i)} {Y = C′.input (pos j)} {W = C.input j}
          (≡⇒≈ (cong C′.input h)) (≈-sym (proj₂ (C′.covers (C.input j) (⊆ _ (C.sound j)))))))

  -- Fewer solutions, fewer classes.
  classes-≤ : r ≤ r′
  classes-≤ = injective⇒≤ pos-inj

-- The number of classes of a fibre is determined by the fibre.
fibre-count-unique : ∀ {m n r r′} {A A′ : Matrix m n} (X : Matrix n 1) → A ≋ A′ →
  Fibre A X r → Fibre A′ X r′ → r ≡ r′
fibre-count-unique {A = A} {A′} X e F F′ = N.≤-antisym
  (Compare.classes-≤ F F′ λ Y → replace (·-cong e ≋-refl) (·-cong e ≋-refl))
  (Compare.classes-≤ F′ F λ Y → replace (·-cong (≋-sym e) ≋-refl) (·-cong (≋-sym e) ≋-refl))
