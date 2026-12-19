{-# OPTIONS --safe --without-K #-}
-- The extension B_φ of C by A is exact and A → B_φ is monic when ρC is
-- left-injective (y·ρC = 0 ⇒ y = 0), so a trivial extension (φ = 0) is a
-- `Freyd.SplitExact.Sequence` and splits.
--
-- Key computation (`blk`): for H = [H₁ | H₂] with H₁ over the A-relations and
-- H₂ over the C-relations,  H·ρ(B_φ) = [H₁ρA + H₂φ | H₂ρC].
--   * Monic: i∘u ≈ i∘v gives H with u = v + H₁ρA + H₂φ and 0 = H₂ρC;
--     injectivity of ρC gives H₂ = 0, so u ≈ v.
--   * Exact: if p∘g ≈ 0 the C-block D₂ of g is H·ρC; then r = D₁ − H·φ is a
--     map X → A (injectivity of ρC compares the witnesses) and
--     g = i∘r + H·(φ | ρC), the second summand being a multiple of the relations.
-- Reference: S. Mac Lane, Homology, Ch. III, §1; C. Weibel, An Introduction to
--   Homological Algebra, §3.4 (Ext¹ via a projective resolution of length 1).
open import Algebra.Bundles using (CommutativeRing)
module Freyd.ExtExact {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; -_; 0#; semiring; refl; sym; trans; +-cong; +-identityʳ; +-identityˡ; zeroʳ; zeroˡ; -‿inverseʳ)
open import Matrix.Base semiring using (Matrix; sum; sum-zero; sum-cong-≋; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-identityˡ; ·-identityʳ; ·-cong; ·-assoc; I)
open import Matrix.BlockCat semiring
open import Freyd.Presentation semiring using (Obj; obj; Map; map; _∘_; _≈P_; _⊞_; ⊞-cong; ≋⇒≈P; ≈P-refl; ≈P-sym; ≈P-trans; ·-distribˡ-⊞; ·-distribʳ-⊞; idM)
open import Freyd.Cokernel semiring using (zeroMap)
open import Freyd.RingBridge R using (zero-·; negM; ⊞-neg; _≈¹_; one; ≈P⇒≈¹; ≈¹⇒≈P)
open import Freyd.ExtGroup R using (_~_; equiv)
open import Freyd.ExtObject R using (ext; i; p; p∘i; s; p∘s)
open import Freyd.SplitExact R using (negM-·ˡ; negM-·ʳ; Sequence; Splitting; split)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (Σ; _,_)
open import Data.Fin.Base using (Fin; _↑ˡ_; _↑ʳ_)
import Relation.Binary.PropositionalEquality as P
open Obj
open Map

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

module _ (A C : Obj) (φ : Matrix (rel C) (gen A)) where

  private
    rA = rel A
    rC = rel C
    gA = gen A
    gC = gen C

  -- H·ρ(B_φ) = [H₁ρA + H₂φ | H₂ρC].
  blk : ∀ {m} (H : Matrix m (rA ℕ.+ rC)) →
    (H · ρ (ext A C φ)) ≋ hcat ((lcols rA rC H · ρ A) ⊞ (rcols rA rC H · φ)) (rcols rA rC H · ρ C)
  blk H = ≋-trans (·-cong (hcat-eta rA rC H) ≋-refl)
    (≋-trans (hcat-vcat (lcols rA rC H) (rcols rA rC H) (hcat (ρ A) Zm) (hcat φ (ρ C)))
    (≋-trans (⊞-cong (·-hcat (lcols rA rC H) (ρ A) Zm) (·-hcat (rcols rA rC H) φ (ρ C)))
    (≋-trans (hcat-⊞ (lcols rA rC H · ρ A) (rcols rA rC H · φ) (lcols rA rC H · Zm {rA} {gC}) (rcols rA rC H · ρ C))
      (hcat-cong {A = (lcols rA rC H · ρ A) ⊞ (rcols rA rC H · φ)} {A′ = (lcols rA rC H · ρ A) ⊞ (rcols rA rC H · φ)} ≋-refl (≋-trans (⊞-cong (zr (lcols rA rC H)) (≋-refl {A = rcols rA rC H · ρ C})) (⊞-zeroˡ _))))))

  module _ (inj : ∀ {m} (Y : Matrix m rC) → (Y · ρ C) ≋ Zm → Y ≋ Zm) where

    private
      -- u · [I | 0] = [u | 0].
      ihat : ∀ {m} (u : Matrix m gA) → (u · hcat I (Zm {gA} {gC})) ≋ hcat u Zm
      ihat u = ≋-trans (·-hcat u I Zm) (hcat-cong (·-identityʳ u) (zr u))

    -- i is monic.
    monic : ∀ {X} (u v : Map X A) → (i A C φ ∘ u) ≈P (i A C φ ∘ v) → u ≈P v
    monic {X} u v eq with ≈P⇒≈¹ eq
    ... | one H e = ≈¹⇒≈P (one H1 left)
      where
      H1 = lcols rA rC H
      H2 = rcols rA rC H
      T = hcat ((H1 · ρ A) ⊞ (H2 · φ)) (H2 · ρ C)
      HB : ∀ r l → (H · ρ (ext A C φ)) r l ≈ T r l
      HB = blk H
      -- equation e, entry (r, l)
      e′ : ∀ r l → (datum u · datum (i A C φ)) r l ≈ (datum v · datum (i A C φ)) r l + (H · ρ (ext A C φ)) r l
      e′ r l = e r l
      right : (H2 · ρ C) ≋ Zm
      right r k = trans (CommutativeRing.reflexive R (P.sym (hcat-↑ʳ ((H1 · ρ A) ⊞ (H2 · φ)) (H2 · ρ C) r k)))
        (trans (sym (HB r (gA ↑ʳ k)))
        (trans (sym (+-identityˡ _)) (trans (+-cong (sym zv) refl) (trans (sym (e′ r (gA ↑ʳ k))) zu))))
        where
        zu : (datum u · datum (i A C φ)) r (gA ↑ʳ k) ≈ 0#
        zu = trans (ihat (datum u) r (gA ↑ʳ k)) (CommutativeRing.reflexive R (hcat-↑ʳ (datum u) Zm r k))
        zv : (datum v · datum (i A C φ)) r (gA ↑ʳ k) ≈ 0#
        zv = trans (ihat (datum v) r (gA ↑ʳ k)) (CommutativeRing.reflexive R (hcat-↑ʳ (datum v) Zm r k))
      H2≋0 : H2 ≋ Zm
      H2≋0 = inj H2 right
      left : datum u ≋ (datum v ⊞ (H1 · ρ A))
      left r k = trans (sym (trans (ihat (datum u) r (k ↑ˡ gC)) (CommutativeRing.reflexive R (hcat-↑ˡ (datum u) Zm r k))))
        (trans (e′ r (k ↑ˡ gC))
        (+-cong (trans (ihat (datum v) r (k ↑ˡ gC)) (CommutativeRing.reflexive R (hcat-↑ˡ (datum v) Zm r k)))
          (trans (HB r (k ↑ˡ gC)) (trans (CommutativeRing.reflexive R (hcat-↑ˡ ((H1 · ρ A) ⊞ (H2 · φ)) (H2 · ρ C) r k))
            (trans (+-cong refl (trans (·-cong H2≋0 (≋-refl {A = φ}) r k) (zl φ r k))) (+-identityʳ _))))))

    -- Exactness at B_φ: a map killed by p factors through i.
    exact : ∀ {X} (g : Map X (ext A C φ)) → (p A C φ ∘ g) ≈P zeroMap X C →
      Σ (Map X A) λ r → g ≈P (i A C φ ∘ r)
    exact {X} g pg with ≈P⇒≈¹ pg
    ... | one H eH = r , ≈¹⇒≈P (one H′ gEq)
      where
      D = datum g
      D1 = lcols gA gC D
      D2 = rcols gA gC D
      W = witness g
      W1 = lcols rA rC W
      W2 = rcols rA rC W
      Bρ = ρ (ext A C φ)
      -- the C-block of D is H·ρC
      pD : (D · vcat (Zm {gA} {gC}) I) ≋ D2
      pD = ≋-trans (·-cong (hcat-eta gA gC D) ≋-refl)
        (≋-trans (hcat-vcat D1 D2 Zm I) (≋-trans (⊞-cong (zr D1) (·-identityʳ D2)) (⊞-zeroˡ _)))
      D2≈ : D2 ≋ (H · ρ C)
      D2≈ r k = trans (sym (pD r k)) (trans (eH r k) (+-identityˡ _))
      -- g respects relations, in blocks
      ρXD : (ρ X · D) ≋ hcat (ρ X · D1) (ρ X · D2)
      ρXD = ≋-trans (·-cong {A = ρ X} ≋-refl (hcat-eta gA gC D)) (·-hcat (ρ X) D1 D2)
      resp′ : hcat (ρ X · D1) (ρ X · D2) ≋ hcat ((W1 · ρ A) ⊞ (W2 · φ)) (W2 · ρ C)
      resp′ = ≋-trans (≋-sym ρXD) (≋-trans (respects g) (blk W))
      respL : (ρ X · D1) ≋ ((W1 · ρ A) ⊞ (W2 · φ))
      respL = hcat-left resp′
      respR : (ρ X · D2) ≋ (W2 · ρ C)
      respR = hcat-right resp′
      -- ρX·H = W2 by injectivity of ρC
      sub-zero : ((ρ X · H) ⊞ negM W2) · ρ C ≋ Zm
      sub-zero r k = trans (·-distribʳ-⊞ (ρ X · H) (negM W2) (ρ C) r k)
        (trans (+-cong (trans (·-assoc (ρ X) H (ρ C) r k) (trans (·-cong {A = ρ X} ≋-refl D2≈′ r k) (respR r k))) (negM-·ˡ W2 (ρ C) r k))
          (-‿inverseʳ _))
        where
        D2≈′ : (H · ρ C) ≋ D2
        D2≈′ = ≋-sym D2≈
      ρXH : (ρ X · H) ≋ W2
      ρXH r k = trans (solve 2 (λ x y → x := (x :+ :- y) :+ y) refl ((ρ X · H) r k) (W2 r k))
        (trans (+-cong (inj ((ρ X · H) ⊞ negM W2) sub-zero r k) refl) (+-identityˡ _))
      Hφ≈ : (ρ X · (H · φ)) ≋ (W2 · φ)
      Hφ≈ = ≋-trans (≋-sym (·-assoc (ρ X) H φ)) (·-cong ρXH ≋-refl)
      r : Map X A
      r = map (D1 ⊞ negM (H · φ)) W1 respect
        where
        respect : (ρ X · (D1 ⊞ negM (H · φ))) ≋ (W1 · ρ A)
        respect rr k = trans (·-distribˡ-⊞ (ρ X) D1 (negM (H · φ)) rr k)
          (trans (+-cong (respL rr k) (trans (negM-·ʳ (ρ X) (H · φ) rr k) (CommutativeRing.-‿cong R (Hφ≈ rr k))))
            (solve 2 (λ a b → (a :+ b) :+ :- b := a) refl ((W1 · ρ A) rr k) ((W2 · φ) rr k)))
      H′ : Matrix (gen X) (rA ℕ.+ rC)
      H′ = hcat (Zm {gen X} {rA}) H
      lH′ : lcols rA rC H′ ≋ Zm
      lH′ rr k = CommutativeRing.reflexive R (hcat-↑ˡ (Zm {gen X} {rA}) H rr k)
      rH′ : rcols rA rC H′ ≋ H
      rH′ rr k = CommutativeRing.reflexive R (hcat-↑ʳ (Zm {gen X} {rA}) H rr k)
      P′ : Matrix (gen X) gA
      P′ = (lcols rA rC H′ · ρ A) ⊞ (rcols rA rC H′ · φ)
      Q′ : Matrix (gen X) gC
      Q′ = rcols rA rC H′ · ρ C
      rhsForm : ((datum r · datum (i A C φ)) ⊞ (H′ · Bρ)) ≋ hcat (datum r ⊞ P′) (Zm ⊞ Q′)
      rhsForm = ≋-trans (⊞-cong (ihat (datum r)) (blk H′)) (hcat-⊞ (datum r) P′ Zm Q′)
      d1 : D1 ≋ (datum r ⊞ P′)
      d1 rr k = trans (solve 2 (λ x y → x := (x :+ :- y) :+ (con (+ 0) :+ y)) refl (D1 rr k) ((H · φ) rr k))
        (+-cong refl (+-cong (sym (trans (·-cong lH′ (≋-refl {A = ρ A}) rr k) (zl (ρ A) rr k)))
          (sym (·-cong rH′ (≋-refl {A = φ}) rr k))))
      d2 : D2 ≋ (Zm ⊞ Q′)
      d2 rr k = trans (D2≈ rr k) (trans (sym (+-identityˡ _)) (+-cong refl (sym (·-cong rH′ (≋-refl {A = ρ C}) rr k))))
      gEq : D ≋ (datum (i A C φ ∘ r) ⊞ (H′ · Bρ))
      gEq = ≋-trans (hcat-eta gA gC D) (≋-trans (hcat-cong d1 d2) (≋-sym rhsForm))

    -- A trivial extension with ρC left-injective splits.
    trivial-sequence : (φ≋0 : φ ≋ Zm) → Sequence A (ext A C φ) C
    trivial-sequence φ≋0 = record
      { i = i A C φ ; p = p A C φ ; s = s A C φ φ≋0
      ; p∘i = p∘i A C φ ; p∘s = p∘s A C φ φ≋0
      ; exact = exact ; monic = monic }

    -- Hence B_0 ≅ A ⊕ C: a retraction r with r∘i = id and i∘r ⊕ s∘p = id.
    trivial-splits : (φ≋0 : φ ≋ Zm) → Splitting (trivial-sequence φ≋0)
    trivial-splits φ≋0 = split (trivial-sequence φ≋0)

    -- Conversely, a section of p forces the class of φ to vanish.
    splits⇒trivial : (sec : Map C (ext A C φ)) → (p A C φ ∘ sec) ≈P idM C → _~_ A C φ Zm
    splits⇒trivial sec ps with ≈P⇒≈¹ ps
    ... | one K eK = equiv U V eq
      where
      S = datum sec
      S1 = lcols gA gC S
      S2 = rcols gA gC S
      Ws = witness sec
      Ws1 = lcols rA rC Ws
      Ws2 = rcols rA rC Ws
      -- the C-block of the section is I + K·ρC
      pS : (S · vcat (Zm {gA} {gC}) I) ≋ S2
      pS = ≋-trans (·-cong (hcat-eta gA gC S) ≋-refl)
        (≋-trans (hcat-vcat S1 S2 Zm I) (≋-trans (⊞-cong (zr S1) (·-identityʳ S2)) (⊞-zeroˡ _)))
      S2≈ : S2 ≋ (I ⊞ (K · ρ C))
      S2≈ r k = trans (sym (pS r k)) (eK r k)
      ρS : (ρ C · S) ≋ (Ws · ρ (ext A C φ))
      ρS = respects sec
      ρS′ : hcat (ρ C · S1) (ρ C · S2) ≋ hcat ((Ws1 · ρ A) ⊞ (Ws2 · φ)) (Ws2 · ρ C)
      ρS′ = ≋-trans (≋-sym (≋-trans (·-cong {A = ρ C} ≋-refl (hcat-eta gA gC S)) (·-hcat (ρ C) S1 S2))) (≋-trans ρS (blk Ws))
      eqL : (ρ C · S1) ≋ ((Ws1 · ρ A) ⊞ (Ws2 · φ))
      eqL = hcat-left ρS′
      eqR : (ρ C · S2) ≋ (Ws2 · ρ C)
      eqR = hcat-right ρS′
      -- Ws2 = I + ρC·K by injectivity of ρC
      E1 : (((I ⊞ (ρ C · K)) · ρ C)) ≋ (ρ C ⊞ (ρ C · (K · ρ C)))
      E1 = ≋-trans (·-distribʳ-⊞ I (ρ C · K) (ρ C)) (⊞-cong (·-identityˡ (ρ C)) (·-assoc (ρ C) K (ρ C)))
      E2 : (Ws2 · ρ C) ≋ (ρ C ⊞ (ρ C · (K · ρ C)))
      E2 = ≋-trans (≋-sym eqR) (≋-trans (·-cong {A = ρ C} ≋-refl S2≈)
        (≋-trans (·-distribˡ-⊞ (ρ C) I (K · ρ C)) (⊞-cong (·-identityʳ (ρ C)) ≋-refl)))
      diff : ((I ⊞ (ρ C · K)) ⊞ negM Ws2) · ρ C ≋ Zm
      diff r k = trans (·-distribʳ-⊞ (I ⊞ (ρ C · K)) (negM Ws2) (ρ C) r k)
        (trans (+-cong (E1 r k) (trans (negM-·ˡ Ws2 (ρ C) r k) (CommutativeRing.-‿cong R (E2 r k))))
          (-‿inverseʳ _))
      Ws2≈ : Ws2 ≋ (I ⊞ (ρ C · K))
      Ws2≈ r k = sym (trans (solve 2 (λ x y → x := (x :+ :- y) :+ y) refl ((I ⊞ (ρ C · K)) r k) (Ws2 r k))
        (trans (+-cong (inj ((I ⊞ (ρ C · K)) ⊞ negM Ws2) diff r k) refl) (+-identityˡ _)))
      U : Matrix gC gA
      U = S1 ⊞ negM (K · φ)
      V : Matrix rC rA
      V = negM Ws1
      Ws2φ : (Ws2 · φ) ≋ (φ ⊞ (ρ C · (K · φ)))
      Ws2φ = ≋-trans (·-cong Ws2≈ ≋-refl) (≋-trans (·-distribʳ-⊞ I (ρ C · K) φ)
        (⊞-cong (·-identityˡ φ) (·-assoc (ρ C) K φ)))
      eq : φ ≋ (Zm ⊞ ((ρ C · U) ⊞ (V · ρ A)))
      eq r k = trans (solve 3 (λ f a b → f := con (+ 0) :+ (((a :+ (f :+ b)) :+ :- b) :+ :- a)) refl (φ r k) ((Ws1 · ρ A) r k) ((ρ C · (K · φ)) r k))
        (+-cong refl (+-cong
          (sym (trans (·-distribˡ-⊞ (ρ C) S1 (negM (K · φ)) r k)
            (trans (+-cong refl (negM-·ʳ (ρ C) (K · φ) r k))
              (+-cong (trans (eqL r k) (+-cong refl (Ws2φ r k))) refl))))
          (sym (negM-·ˡ Ws1 (ρ A) r k))))

  -- A vanishing class gives a section of p (no injectivity needed).
  trivial⇒section : _~_ A C φ Zm → Σ (Map C (ext A C φ)) λ sec → (p A C φ ∘ sec) ≈P idM C
  trivial⇒section (equiv U V e) = sec , sp
    where
    Bρ = ρ (ext A C φ)
    sec : Map C (ext A C φ)
    sec = map (hcat U I) (hcat (negM V) I) respect
      where
      respect : (ρ C · hcat U I) ≋ (hcat (negM V) I · Bρ)
      respect = ≋-trans (·-hcat (ρ C) U I)
        (≋-trans (hcat-cong ≋-refl (·-identityʳ (ρ C)))
        (≋-sym (≋-trans (blk (hcat (negM V) I))
          (hcat-cong part1 part2))))
        where
        L : lcols rA rC (hcat (negM V) I) ≋ negM V
        L r k = CommutativeRing.reflexive R (hcat-↑ˡ (negM V) (I {rC}) r k)
        Rr : rcols rA rC (hcat (negM V) I) ≋ I
        Rr r k = CommutativeRing.reflexive R (hcat-↑ʳ (negM V) (I {rC}) r k)
        -- −V·ρA + I·φ = ρC·U, from φ = ρC·U + V·ρA
        part1 : (((lcols rA rC (hcat (negM V) I) · ρ A) ⊞ (rcols rA rC (hcat (negM V) I) · φ))) ≋ (ρ C · U)
        part1 r k = trans (+-cong (trans (·-cong L (≋-refl {A = ρ A}) r k) (negM-·ˡ V (ρ A) r k)) (trans (·-cong Rr (≋-refl {A = φ}) r k) (·-identityˡ φ r k)))
          (trans (+-cong (refl {x = - ((V · ρ A) r k)}) (trans (e r k) (+-identityˡ _)))
            (solve 2 (λ a b → :- b :+ (a :+ b) := a) refl ((ρ C · U) r k) ((V · ρ A) r k)))
        part2 : (rcols rA rC (hcat (negM V) I) · ρ C) ≋ ρ C
        part2 = ≋-trans (·-cong Rr (≋-refl {A = ρ C})) (·-identityˡ (ρ C))
    sp : (p A C φ ∘ sec) ≈P idM C
    sp = ≋⇒≈P (≋-trans (hcat-vcat U I (Zm {gA} {gC}) I) (≋-trans (⊞-cong (zr U) (·-identityˡ (I {gC}))) (⊞-zeroˡ _)))
