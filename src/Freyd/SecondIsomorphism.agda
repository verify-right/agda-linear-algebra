{-# OPTIONS --safe --without-K #-}

open import Algebra.Bundles using (CommutativeRing)

module Freyd.SecondIsomorphism {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (semiring; _+_; _≈_; 0#; refl; sym; trans; +-cong;
  +-comm; +-identityʳ; +-identityˡ; +-group)
open import Algebra.Properties.Group +-group using (∙-cancelʳ)
open import Data.Nat.Base as ℕ using ()
open import Data.Fin.Base using (zero; suc; splitAt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (proj₁; proj₂)
open import Matrix.Base semiring using (Matrix; _·_; _≋_; I; O; ·-identityʳ; ·-zeroʳ)
open import Freyd.Presentation semiring using (Obj; obj; Map; map; idM; _∘_; _≈P_; _⊞_; ≋⇒≈P)
open import Freyd.Cokernel semiring using (stack; stack-·; stack-cong)
open import Freyd.RingBridge R using (negM; zero-·; ⊞-neg; one; ≈¹⇒≈P)
open import Freyd.Kernel R using (WeakKernel; split-product; hcat-product; colL; colR;
  hcat; colL-hcat; colR-hcat; neg-cancelˡ)
open import Freyd.RowIntersection R using (module Pullback)

private
  join-columns : ∀ {m k a b} (M : Matrix m k) (U : Matrix k a) (V : Matrix k b) →
    (M · hcat U V) ≋ hcat (M · U) (M · V)
  join-columns {a = a} M U V i j with splitAt a j
  ... | inj₁ _ = refl
  ... | inj₂ _ = refl

  hcat-cong : ∀ {m a b} {U U′ : Matrix m a} {V V′ : Matrix m b} →
    U ≋ U′ → V ≋ V′ → hcat U V ≋ hcat U′ V′
  hcat-cong {a = a} e f i j with splitAt a j
  ... | inj₁ l = e i l
  ... | inj₂ l = f i l

  project-left : ∀ {m a b} (M : Matrix m (a ℕ.+ b)) →
    (M · stack (I {a}) O) ≋ colL {q = b} M
  project-left {a = a} {b} M i j =
    trans (split-product M I O i j)
      (trans (+-cong (·-identityʳ (colL {q = b} M) i j) (·-zeroʳ (colR {p = a} M) i j))
        (+-identityʳ _))

  block-id : ∀ a b → I {a ℕ.+ b} ≋ hcat (stack (I {a}) (O {b})) (stack (O {a}) (I {b}))
  block-id ℕ.zero b i j = refl
  block-id (ℕ.suc a) b zero zero = refl
  block-id (ℕ.suc a) b zero (suc j) with splitAt a j
  ... | inj₁ _ = refl
  ... | inj₂ _ = refl
  block-id (ℕ.suc a) b (suc i) zero with splitAt a i
  ... | inj₁ _ = refl
  ... | inj₂ _ = refl
  block-id (ℕ.suc a) b (suc i) (suc j) with splitAt a i | splitAt a j | block-id a b i j
  ... | inj₁ _ | inj₁ _ | e = e
  ... | inj₁ _ | inj₂ _ | e = e
  ... | inj₂ _ | inj₁ _ | e = e
  ... | inj₂ _ | inj₂ _ | e = e

module Quotients (WK : WeakKernel) {a b n} (A : Matrix a n) (B : Matrix b n) where
  open WeakKernel WK
  private
    module P = Pullback WK A B
    S = stack A B
    k = proj₁ (ker S)
    K = proj₂ (ker S)
    E : Matrix a (a ℕ.+ b)
    E = hcat I O
    J : Matrix b (a ℕ.+ b)
    J = hcat O I
    F : Matrix (a ℕ.+ b) a
    F = stack I O
    G : Matrix (a ℕ.+ b) b
    G = stack O I
    Q = stack K J

  -- Relations of the left quotient are the coefficient preimage of span B.
  -- The right quotient starts with all relations of the sum and kills the B generators.
  left right : Obj
  left = obj a P.generators P.preimage
  right = obj (a ℕ.+ b) (k ℕ.+ b) Q

  private
    X = P.preimage
    Y = P.rightCoefficients

    signed : (hcat X (negM Y) · S) ≋ O
    signed i j = trans (hcat-product X (negM Y) A B i j)
      (trans (+-cong (P.agrees i j) refl) (neg-cancelˡ Y B i j))

    matches : (colL {q = b} K · A) ≋ (negM (colR {p = a} K) · B)
    matches i j =
      ∙-cancelʳ _ _ _ (trans (sym (split-product K A B i j))
        (trans (ker-zero S i j) (sym (trans (+-comm _ _) (neg-cancelˡ (colR {p = a} K) B i j)))))

    forward-factor = ker-fact S (hcat X (negM Y)) signed
    backward-factor = P.factor (colL {q = b} K) (negM (colR {p = a} K)) matches

    forward-respects : (X · E) ≋ (hcat (proj₁ forward-factor) Y · Q)
    forward-respects i j = trans (join-columns X I O i j)
      (trans (hcat-cong {U = X · I} {U′ = X} {V = X · O {a} {b}} {V′ = O}
                (·-identityʳ X) (·-zeroʳ X) i j)
        (sym (trans (hcat-product (proj₁ forward-factor) Y K J i j)
          (trans (+-cong (proj₂ forward-factor i j) (YJ i j)) (sum-blocks i j)))))
      where
      YJ : (Y · J) ≋ hcat (O {P.generators} {a}) Y
      YJ i j = trans (join-columns Y O I i j)
        (hcat-cong {U = Y · O {b} {a}} {U′ = O} {V = Y · I} {V′ = Y}
          (·-zeroʳ Y) (·-identityʳ Y) i j)
      sum-blocks : (hcat X (negM Y) ⊞ hcat O Y) ≋ hcat X (O {P.generators} {b})
      sum-blocks i j with splitAt a j
      ... | inj₁ _ = +-identityʳ _
      ... | inj₂ y = trans (+-comm _ _) (⊞-neg Y i y)

    backward-respects : (Q · F) ≋ (stack (proj₁ backward-factor) O · X)
    backward-respects i j = trans (stack-· K J F i j)
      (trans (stack-cong {A = K · F} {A′ = proj₁ backward-factor · X}
                {B = J · F} {B′ = O · X}
                (λ l t → trans (project-left K l t) (sym (proj₁ (proj₂ backward-factor) l t)))
                (λ l t → trans (project-left J l t)
                  (trans (colL-hcat (O {b} {a}) I l t) (sym (zero-· X l t)))) i j)
        (sym (stack-· (proj₁ backward-factor) O X i j)))

  forward : Map left right
  forward = map E (hcat (proj₁ forward-factor) Y) forward-respects

  backward : Map right left
  backward = map F (stack (proj₁ backward-factor) O) backward-respects

  backward-forward : (backward ∘ forward) ≈P idM left
  backward-forward = ≋⇒≈P (λ i j → trans (project-left E i j) (colL-hcat (I {a}) (O {a} {b}) i j))

  forward-backward : (forward ∘ backward) ≈P idM right
  forward-backward = ≈¹⇒≈P (one (hcat O (negM G)) round-trip)
    where
    correction : (hcat O (negM G) · Q) ≋ hcat (O {a ℕ.+ b} {a}) (negM G)
    correction i j = trans (hcat-product O (negM G) K J i j)
      (trans (+-cong (zero-· K i j) (negative-GJ i j)) (+-identityˡ _))
      where
      negative-GJ : (negM G · J) ≋ hcat (O {a ℕ.+ b} {a}) (negM G)
      negative-GJ i j = trans (join-columns (negM G) O I i j)
        (hcat-cong {U = negM G · O {b} {a}} {U′ = O} {V = negM G · I} {V′ = negM G}
          (·-zeroʳ (negM G)) (·-identityʳ (negM G)) i j)

    block-sum : (hcat F G ⊞ hcat O (negM G)) ≋ hcat F (O {a ℕ.+ b} {b})
    block-sum i j with splitAt a j
    ... | inj₁ _ = +-identityʳ _
    ... | inj₂ y = ⊞-neg G i y

    round-trip : (F · E) ≋ (I ⊞ (hcat O (negM G) · Q))
    round-trip i j = trans (join-columns F I O i j)
      (trans (hcat-cong {U = F · I} {U′ = F} {V = F · O {a} {b}} {V′ = O}
                (·-identityʳ F) (·-zeroʳ F) i j)
        (sym (trans (+-cong (block-id a b i j) (correction i j)) (block-sum i j))))
