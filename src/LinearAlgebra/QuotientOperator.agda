{-# OPTIONS --safe --without-K #-}
-- The operator induced on a quotient (atg_11 §3.4, §7 Case A).
--
-- Let Q : r × n and S : n × r with Q·S = I (so Q is a quotient map V → V/W with W = ker Q and S a section), and d : n × n
-- with d(W) ⊆ W. The induced operator is d̄ = Q·d·S. Then
--   Q·d = d̄·Q                                           (`intertwine`),
--   d̄ does not depend on the section S                    (`section-independent`),
--   d·d = 0 ⇒ d̄·d̄ = 0                                    (`induced-square-zero`).
-- Only invariance of W is used; nothing is asserted about homology.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.QuotientOperator {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong; dot-add; dot-scale; Kernel)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-col; dot-sym)
open import LinearAlgebra.TensorKernel isField inverse nontrivial using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-right; Id-left; zero-left; zero-right)
open CommutativeRing Field using (_+_; _*_; -_; 0#; 1#; +-identityˡ; -‿inverseʳ)
open import Ring.IntegerSolver Field using (solve; _:=_; _:+_; _:*_; :-_)

-- Matrix–vector product for rectangular matrices.
actR : ∀ {m n} → Matrix m n → Row n → Row m
actR A x a = dot (A a) x

private
  dot-congˡ : ∀ {n} (r s x : Row n) → (∀ i → r i ≡ s i) → dot r x ≡ dot s x
  dot-congˡ r s x e = trans (dot-sym r x) (trans (dot-cong x e) (dot-sym x s))

  dot-+ʳ : ∀ {n} (r x y : Row n) → dot r (λ a → x a + y a) ≡ dot r x + dot r y
  dot-+ʳ r x y = trans (dot-sym r _) (trans (dot-add x y r) (cong₂ _+_ (dot-sym x r) (dot-sym y r)))

  actR-∙ : ∀ {m n p} (A : Matrix m n) (B : Matrix n p) x a → actR (A ∙ B) x a ≡ actR A (actR B x) a
  actR-∙ A B x a = Product.assoc A B a x

  actR-≈ : ∀ {m n} {A B : Matrix m n} → A ≈ B → ∀ x a → actR A x a ≡ actR B x a
  actR-≈ {A = A} {B} e x a = dot-congˡ (A a) (B a) x (e a)

  -- a + b = b ⇒ a = 0.
  cancel0 : ∀ a b → a + b ≡ b → a ≡ 0#
  cancel0 a b e = trans (solve 2 (λ a b → a := (a :+ b) :+ :- b) refl a b)
    (trans (cong (_+ - b) e) (-‿inverseʳ b))

  -- Matrices are determined by their action on vectors.
  by-action : ∀ {m n} {A B : Matrix m n} → (∀ x a → actR A x a ≡ actR B x a) → A ≈ B
  by-action {A = A} {B} h a j = trans (sym (dot-col (A a) j)) (trans (h (λ b → Id _ b j) a) (dot-col (B a) j))

module _ {r n} (Q : Matrix r n) (S : Matrix n r) (d : Matrix n n) (QS : Q ∙ S ≈ Id r)
  (inv : ∀ w → Kernel Q w → Kernel Q (actR d w)) where

  -- The induced operator.
  dbar : Matrix r r
  dbar = (Q ∙ d) ∙ S

  private
    y : Row n → Row n
    y x = actR S (actR Q x)

    w : Row n → Row n
    w x a = x a + - y x a

    Qy : ∀ x a → actR Q (y x) a ≡ actR Q x a
    Qy x a = trans (sym (actR-∙ Q S (actR Q x) a)) (trans (actR-≈ QS (actR Q x) a) (dot-row a (actR Q x)))

    split : ∀ x a → x a ≡ w x a + y x a
    split x a = solve 2 (λ u v → u := (u :+ :- v) :+ v) refl (x a) (y x a)

    decomp : ∀ x a → actR Q x a ≡ actR Q (w x) a + actR Q (y x) a
    decomp x a = trans (dot-cong (Q a) (split x)) (dot-+ʳ (Q a) (w x) (y x))

    Qw : ∀ x a → actR Q (w x) a ≡ 0#
    Qw x a = cancel0 (actR Q (w x) a) (actR Q x a) (trans (cong (actR Q (w x) a +_) (sym (Qy x a))) (sym (decomp x a)))

    -- Q·d·x = Q·d·(S·Q·x): d preserves ker Q.
    Qd : ∀ x a → actR (Q ∙ d) x a ≡ actR (Q ∙ d) (y x) a
    Qd x a = trans (actR-∙ Q d x a) (trans (dot-cong (Q a) dsplit)
      (trans (dot-+ʳ (Q a) (actR d (w x)) (actR d (y x)))
        (trans (cong (_+ actR Q (actR d (y x)) a) (inv (w x) (λ i → Qw x i) a))
          (trans (+-identityˡ _) (sym (actR-∙ Q d (y x) a))))))
      where
      dsplit : ∀ b → actR d x b ≡ actR d (w x) b + actR d (y x) b
      dsplit b = trans (dot-cong (d b) (split x)) (dot-+ʳ (d b) (w x) (y x))

  intertwine : Q ∙ d ≈ dbar ∙ Q
  intertwine = by-action λ x a → trans (Qd x a) (trans (sym (actR-∙ (Q ∙ d) S (actR Q x) a)) (sym (actR-∙ dbar Q x a)))

  -- The induced operator does not depend on the section.
  section-independent : ∀ (S′ : Matrix n r) → Q ∙ S′ ≈ Id r → (Q ∙ d) ∙ S′ ≈ dbar
  section-independent S′ QS′ = ≈-trans (∙-congˡ S′ intertwine) (≈-trans (∙-assoc dbar Q S′) (≈-trans (∙-congʳ dbar QS′) (Id-right dbar)))

  induced-square-zero : (∀ i j → (d ∙ d) i j ≡ 0#) → ∀ i j → (dbar ∙ dbar) i j ≡ 0#
  induced-square-zero dd i j = chain i j
    where
    zeroQ : ∀ i j → ((Q ∙ (d ∙ d)) ∙ S) i j ≡ 0#
    zeroQ = zero-left {A = Q ∙ (d ∙ d)} S (zero-right Q {B = d ∙ d} dd)
    -- (Q d) d = Q (d d), and dbar·Q = Q·d.
    step1 : (dbar ∙ dbar) ≈ ((dbar ∙ dbar) ∙ Id r)
    step1 = ≈-sym (Id-right (dbar ∙ dbar))
    step2 : ((dbar ∙ dbar) ∙ Id r) ≈ ((dbar ∙ dbar) ∙ (Q ∙ S))
    step2 = ∙-congʳ (dbar ∙ dbar) (≈-sym QS)
    step3 : ((dbar ∙ dbar) ∙ (Q ∙ S)) ≈ (((dbar ∙ dbar) ∙ Q) ∙ S)
    step3 = ≈-sym (∙-assoc (dbar ∙ dbar) Q S)
    step4 : ((dbar ∙ dbar) ∙ Q) ≈ (Q ∙ (d ∙ d))
    step4 = ≈-trans (∙-assoc dbar dbar Q) (≈-trans (∙-congʳ dbar (≈-sym intertwine))
      (≈-trans (≈-sym (∙-assoc dbar Q d)) (≈-trans (∙-congˡ d (≈-sym intertwine)) (∙-assoc Q d d))))
    chain : ∀ i j → (dbar ∙ dbar) i j ≡ 0#
    chain i j = trans (step1 i j) (trans (step2 i j) (trans (step3 i j) (trans (∙-congˡ S step4 i j) (zeroQ i j))))

-- Change of quotient coordinates: Q′ = G·Q, S′ = S·H with G·H = I gives d̄′ = G·d̄·H (`change-coordinates`) and
-- Q′·S′ = I (`change-section`).
module _ {r n} (G H : Matrix r r) (Q : Matrix r n) (S : Matrix n r) (d : Matrix n n) where

  change-coordinates : ((G ∙ Q) ∙ d) ∙ (S ∙ H) ≈ (G ∙ ((Q ∙ d) ∙ S)) ∙ H
  change-coordinates = ≈-trans (≈-sym (∙-assoc ((G ∙ Q) ∙ d) S H))
    (∙-congˡ H (≈-trans (∙-congˡ S (∙-assoc G Q d)) (∙-assoc G (Q ∙ d) S)))

  change-section : Q ∙ S ≈ Id r → G ∙ H ≈ Id r → (G ∙ Q) ∙ (S ∙ H) ≈ Id r
  change-section QS GH = ≈-trans (∙-assoc G Q (S ∙ H))
    (≈-trans (∙-congʳ G (≈-trans (≈-sym (∙-assoc Q S H)) (≈-trans (∙-congˡ H QS) (Id-left H)))) GH)
