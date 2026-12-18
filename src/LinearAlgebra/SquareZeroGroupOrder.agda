{-# OPTIONS --safe --without-K #-}
-- The group-order form of the square-zero count (atg_11 §6, N_{M,L}(q)):  for M = 2L + H,
--   N_{M,L} · |GL_H| · |GL_L| · q^{L² + 2LH} = |GL_M|,       |GL_n| = ∏_{i<n}(qⁿ − qⁱ)          (`group-order-form`).
-- Proof: `SquareZeroFormula.square-zero-count` gives N·|GL_L| = F(M,L)·F(M−L,L), and the product splitting
-- F(R+t, S+R) = F(R+t, R) · q^{S·R} · F(t, S) (`F-split`) applied twice gives |GL_M| = F(M,L)·F(M−L,L)·|GL_H|·q^{L²+2LH}.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.SquareZeroGroupOrder {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc)
import Data.Nat.Properties as NP
import Data.Nat.Tactic.RingSolver as NR
open import Data.Integer.Base as ℤ using (ℤ; +_; _+_; _*_; _-_; _^_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong; cong₂)
open import LinearAlgebra.RankCountClosed isField inverse nontrivial using (F; qz)

pow-+ : ∀ a b → qz ^ (a ℕ.+ b) ≡ qz ^ a * qz ^ b
pow-+ a b = ZP.^-distribˡ-+-* qz a b

-- F(R+t, S+R) = F(R+t, R) · q^{S·R} · F(t, S).
F-split : ∀ R t S → F (R ℕ.+ t) (S ℕ.+ R) ≡ F (R ℕ.+ t) R * qz ^ (S ℕ.* R) * F t S
F-split R t zero = sym (ring (F (R ℕ.+ t) R))
  where
  ring : ∀ f → f * (+ 1) * (+ 1) ≡ f
  ring = solve-∀
F-split R t (suc S) = trans (cong (_* (qz ^ (R ℕ.+ t) - qz ^ (S ℕ.+ R))) (F-split R t S))
  (trans (step (F (R ℕ.+ t) R) (qz ^ (S ℕ.* R)) (F t S) (qz ^ R) (qz ^ t) (qz ^ S) (qz ^ (R ℕ.+ t)) (qz ^ (S ℕ.+ R)) (pow-+ R t) (pow-+ S R))
    (cong (λ w → F (R ℕ.+ t) R * w * (F t S * (qz ^ t - qz ^ S))) (sym (pow-+ R (S ℕ.* R)))))
  where
  step : ∀ f p g r y s ry sr → ry ≡ r * y → sr ≡ s * r →
    (f * p * g) * (ry - sr) ≡ f * (r * p) * (g * (y - s))
  step f p g r y s ry sr e1 e2 = trans (cong (λ t → (f * p * g) * (t - sr)) e1)
    (trans (cong (λ t → (f * p * g) * (r * y - t)) e2) (ring f p g r y s))
    where
    ring : ∀ f p g r y s → (f * p * g) * (r * y - s * r) ≡ f * (r * p) * (g * (y - s))
    ring = solve-∀

-- Generic algebra behind `group-order-form`, stated on variables so that no `F` is unfolded.
group-gen : ∀ (N fhh fll fml fl q1 q2 Q : ℤ) → N * fll ≡ fml * fl → Q ≡ q1 * q2 →
  N * fhh * fll * Q ≡ fml * q1 * (fl * q2 * fhh)
group-gen N fhh fll fml fl q1 q2 Q hN hQ =
  trans (cong (N * fhh * fll *_) hQ)
    (trans (ring N fhh fll q1 q2)
      (trans (cong (λ t → t * (fhh * q1 * q2)) hN) (ring′ fml fl fhh q1 q2)))
  where
  ring : ∀ N fhh fll q1 q2 → N * fhh * fll * (q1 * q2) ≡ (N * fll) * (fhh * q1 * q2)
  ring = solve-∀
  ring′ : ∀ fml fl fhh q1 q2 → (fml * fl) * (fhh * q1 * q2) ≡ fml * q1 * (fl * q2 * fhh)
  ring′ = solve-∀

-- Group-order form. Hypothesis: the count relation  Ncount · F L L = F M L · F (M−L) L  with M = L + (L + H).
group-order-form : ∀ L H (Ncount : ℤ) → Ncount * F L L ≡ F (L ℕ.+ (L ℕ.+ H)) L * F (L ℕ.+ H) L →
  Ncount * F H H * F L L * qz ^ (L ℕ.* L ℕ.+ 2 ℕ.* L ℕ.* H) ≡ F (L ℕ.+ (L ℕ.+ H)) (L ℕ.+ (L ℕ.+ H))
group-order-form L H N hN =
  trans (group-gen N (F H H) (F L L) (F M L) (F (L ℕ.+ H) L) (qz ^ ((L ℕ.+ H) ℕ.* L)) (qz ^ (H ℕ.* L))
           (qz ^ (L ℕ.* L ℕ.+ 2 ℕ.* L ℕ.* H)) hN expo)
        (sym (trans s1 (cong (λ b → F M L * qz ^ ((L ℕ.+ H) ℕ.* L) * b) s2′)))
  where
  M = L ℕ.+ (L ℕ.+ H)
  s1 : F M M ≡ F M L * qz ^ ((L ℕ.+ H) ℕ.* L) * F (L ℕ.+ H) (L ℕ.+ H)
  s1 = trans (sym (cong (F M) (NP.+-comm (L ℕ.+ H) L))) (F-split L (L ℕ.+ H) (L ℕ.+ H))
  s2′ : F (L ℕ.+ H) (L ℕ.+ H) ≡ F (L ℕ.+ H) L * qz ^ (H ℕ.* L) * F H H
  s2′ = trans (cong (F (L ℕ.+ H)) (NP.+-comm L H)) (F-split L H H)
  ee : L ℕ.* L ℕ.+ 2 ℕ.* L ℕ.* H ≡ (L ℕ.+ H) ℕ.* L ℕ.+ H ℕ.* L
  ee = nat-ring L H
    where nat-ring : ∀ L H → L ℕ.* L ℕ.+ 2 ℕ.* L ℕ.* H ≡ (L ℕ.+ H) ℕ.* L ℕ.+ H ℕ.* L
          nat-ring = NR.solve-∀
  expo : qz ^ (L ℕ.* L ℕ.+ 2 ℕ.* L ℕ.* H) ≡ qz ^ ((L ℕ.+ H) ℕ.* L) * qz ^ (H ℕ.* L)
  expo = trans (cong (qz ^_) ee) (pow-+ ((L ℕ.+ H) ℕ.* L) (H ℕ.* L))
