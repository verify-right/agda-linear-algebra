{-# OPTIONS --safe --without-K #-}
-- Exact kernel count of a composite modulo Q.
-- Let I(A,B) = {Z : A·Z ≈ 0 and Z ≈ B·Y for some Y} = ker A ∩ im B, counted by classes modulo Q.
-- Restricting B gives a map  ker(A·B) → I(A,B)  whose fibres are the translates of ker B, so
--     #ker(A·B) = #I(A,B) · #ker B.
-- This sharpens the inequality of `Arithmetic.FibreComposition.Count.count-≤`, where I(A,B) is replaced by ker A.
-- Hypotheses: every fibre of B has rb classes (as for the Smith fibres of `Arithmetic.MatrixFibre`),
-- and the class systems of ker(A·B) and I(A,B) are given.
open import Data.Integer.Base using (ℤ)
module Arithmetic.FibreIntersection (Q : ℤ) where

open import Data.Nat.Base as N using (ℕ; _≤_)
import Data.Nat.Properties as N
open import Data.Fin.Base using (Fin; combine; remQuot)
open import Data.Fin.Properties using (combine-remQuot; injective⇒≤; _≟_; any?)
open import Data.Product.Base using (∃; _,_; _×_; proj₁; proj₂; uncurry)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
import Data.Integer.Properties as Z
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Arithmetic.ModularFibre Q
open import Arithmetic.MatrixFibre Q using (Classes; Fibre)
open import Arithmetic.FibreComposition Q using (≈-refl; ≈-sym; ≈-trans; ≡⇒≈)
import Data.Fin.Properties as F

private
  -- Pairs of indices, read through `remQuot`, stay distinct under an injective map of pairs.
  uncurry-remQuot-injective : ∀ {a b c} (f : Fin a → Fin b → Fin c) →
    (∀ p q → uncurry f p ≡ uncurry f q → p ≡ q) →
    ∀ {i j : Fin (a N.* b)} → uncurry f (remQuot {a} b i) ≡ uncurry f (remQuot {a} b j) → i ≡ j
  uncurry-remQuot-injective {a} {b} f f-inj {i} {j} h = trans (sym (combine-remQuot {a} b i))
    (trans (cong (uncurry combine) (f-inj (remQuot {a} b i) (remQuot {a} b j) h)) (combine-remQuot {a} b j))

-- ker A ∩ im B.
Inter : ∀ {m n l} → Matrix m n → Matrix n l → Matrix n 1 → Set
Inter {l = l} A B Z = (A · Z ≈ A · O) × (∃ λ (Y : Matrix l 1) → B · Y ≈ Z)

module Exact {m n l r ri rb} (A : Matrix m n) (B : Matrix n l)
  (FAB : Fibre (A · B) O r) (C : Classes (Inter A B) ri) (FB : ∀ Y → Fibre B Y rb) where
  private
    module FAB = Classes FAB
    module C = Classes C
    module FB Y = Classes (FB Y)

    -- A·(B·O) ≋ A·O.
    zero-img : A · (B · O {l} {1}) ≋ A · O
    zero-img = ·-cong {A = A} ≋-refl (·-zeroʳ B)

    -- Elements of ker(A·B) have B·Y ∈ ker A.
    ker-in : ∀ Y → (A · B) · Y ≈ (A · B) · O → A · (B · Y) ≈ A · O
    ker-in Y p = replace (·-assoc A B Y) (≋-trans (·-assoc A B O) zero-img) p

  -- (≤) #ker(A·B) ≤ #I · #ker B: send a class Yᵢ to (class of B·Yᵢ in I, class of Yᵢ in the B-fibre of the first Yⱼ with the same image).
  module Upper where
    Y : Fin r → Matrix l 1
    Y = FAB.input

    a : Fin r → Fin ri
    a i = proj₁ (C.covers (B · Y i) (ker-in (Y i) (FAB.sound i) , Y i , ≈-refl))

    ab : ∀ i → B · Y i ≈ C.input (a i)
    ab i = proj₂ (C.covers (B · Y i) (ker-in (Y i) (FAB.sound i) , Y i , ≈-refl))

    same : ∀ i j → a i ≡ a j → B · Y i ≈ B · Y j
    same i j e = ≈-trans {X = B · Y i} {Y = C.input (a i)} {W = B · Y j} (ab i)
      (≈-trans {X = C.input (a i)} {Y = C.input (a j)} {W = B · Y j} (≡⇒≈ (cong C.input e)) (≈-sym (ab j)))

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
      pi = same i j (trans e (sym aj))
      pi′ = same i′ j (trans e′ (sym aj))

    ψ : Fin r → Fin (ri N.* rb)
    ψ i = combine (a i) (G (a i) (search (a i)) i refl)

    inj-G′ : ∀ c c′ → c ≡ c′ → ∀ i i′ (e : a i ≡ c) (e′ : a i′ ≡ c′) →
      G c (search c) i e ≡ G c′ (search c′) i′ e′ → i ≡ i′
    inj-G′ c .c refl i i′ e e′ = inj-G c (search c) i i′ e e′

    ψ-inj : ∀ {i i′} → ψ i ≡ ψ i′ → i ≡ i′
    ψ-inj {i} {i′} h with F.combine-injective (a i) _ (a i′) _ h
    ... | ea , eg = inj-G′ (a i) (a i′) ea i i′ refl refl eg

  upper : r ≤ ri N.* rb
  upper = injective⇒≤ Upper.ψ-inj

  -- (≥) #I · #ker B ≤ #ker(A·B): the B-fibre over a preimage Yc of the class c consists of kernel elements of A·B.
  module Lower where
    pre : Fin ri → Matrix l 1
    pre c = proj₁ (proj₂ (C.sound c))

    pre-eq : ∀ c → B · pre c ≈ C.input c
    pre-eq c = proj₂ (proj₂ (C.sound c))

    W : Fin ri → Fin rb → Matrix l 1
    W c d = FB.input (pre c) d

    -- B·W ≈ B·pre c ≈ C.input c, so A·B·W ≈ 0.
    BW : ∀ c d → B · W c d ≈ C.input c
    BW c d = ≈-trans {X = B · W c d} {Y = B · pre c} {W = C.input c} (FB.sound (pre c) d) (pre-eq c)

    W-ker : ∀ c d → (A · B) · W c d ≈ (A · B) · O
    W-ker c d = replace (≋-sym (·-assoc A B (W c d))) (≋-sym (≋-trans (·-assoc A B O) zero-img))
      (≈-trans {X = A · (B · W c d)} {Y = A · C.input c} {W = A · O}
        (multiply A (BW c d)) (proj₁ (C.sound c)))

    idx : Fin ri → Fin rb → Fin r
    idx c d = proj₁ (FAB.covers (W c d) (W-ker c d))

    idx-eq : ∀ c d → W c d ≈ FAB.input (idx c d)
    idx-eq c d = proj₂ (FAB.covers (W c d) (W-ker c d))

    idx-≈ : ∀ {c d c′ d′} → idx c d ≡ idx c′ d′ → W c d ≈ W c′ d′
    idx-≈ {c} {d} {c′} {d′} h = ≈-trans {X = W c d} {Y = FAB.input (idx c d)} {W = W c′ d′} (idx-eq c d)
      (≈-trans {X = FAB.input (idx c d)} {Y = FAB.input (idx c′ d′)} {W = W c′ d′}
        (≡⇒≈ (cong FAB.input h)) (≈-sym (idx-eq c′ d′)))

    step1 : ∀ {c d c′ d′} → idx c d ≡ idx c′ d′ → c ≡ c′
    step1 {c} {d} {c′} {d′} h = C.unique c c′
      (≈-trans {X = C.input c} {Y = B · W c d} {W = C.input c′} (≈-sym (BW c d))
        (≈-trans {X = B · W c d} {Y = B · W c′ d′} {W = C.input c′} (multiply B (idx-≈ h)) (BW c′ d′)))

    step2 : ∀ {c d d′} → idx c d ≡ idx c d′ → d ≡ d′
    step2 {c} h = FB.unique (pre c) _ _ (idx-≈ h)

    inj-aux : ∀ {c d c′ d′} → idx c d ≡ idx c′ d′ → c ≡ c′ → (c , d) ≡ (c′ , d′)
    inj-aux {c} {d} {c′} {d′} h refl = cong (c ,_) (step2 {c} {d} {d′} h)

    inj : ∀ {c d c′ d′} → idx c d ≡ idx c′ d′ → (c , d) ≡ (c′ , d′)
    inj {c} {d} {c′} {d′} h = inj-aux {c} {d} {c′} {d′} h (step1 {c} {d} {c′} {d′} h)

    g : Fin (ri N.* rb) → Fin r
    g i = uncurry idx (remQuot {ri} rb i)

    pair-inj : ∀ p q → uncurry idx p ≡ uncurry idx q → p ≡ q
    pair-inj (c , d) (c′ , d′) = inj

    g-inj : ∀ {i j} → g i ≡ g j → i ≡ j
    g-inj = uncurry-remQuot-injective idx pair-inj

  lower : ri N.* rb ≤ r
  lower = injective⇒≤ Lower.g-inj

  -- The exact count.
  count-exact : r ≡ ri N.* rb
  count-exact = N.≤-antisym upper lower
