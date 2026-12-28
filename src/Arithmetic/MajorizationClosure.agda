{-# OPTIONS --safe --without-K #-}
-- Majorization is preserved by sorted concatenation, translation and nonnegative scaling.
--
-- Excess is additive under concatenation (`excess-++`) and invariant under permutation (`excess-↭`), so
-- by the Legendre criterion (`Arithmetic.Legendre.≼⇒excess`, `excess⇒≼`):
--   `⊕-mono`: for decreasing a, b, c, d with equal lengths and totals pairwise,
--             (P a ≤ P b and P c ≤ P d pointwise) ⇒ P (a ⊕ c) ≤ P (b ⊕ d) pointwise.
-- Translation and scaling act on prefix sums directly:
--   `P-shift`: P k (map (_+ s) γ) = P k γ + k·s for k ≤ length γ, hence `shift-mono`;
--   `P-scale`: P k (map (n *_) γ) = n · P k γ, hence `scale-mono` for n ≥ 0.
-- Reference: Cornut–Peche Irissarry §1.5.1; Marshall–Olkin–Arnold, Inequalities, Ch. 5 (preservation of
-- majorization).
module Arithmetic.MajorizationClosure where

open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; refl; prep; swap; trans)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n) renaming (_≤_ to _≤ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; _⊔_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
import Data.Integer.Base
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (P; T)
open import Arithmetic.SortedConcat using (Decreasing; _⊕_; ⊕-decreasing; ⊕-length; ⊕-total; module S)
open import Arithmetic.Majorization using (length-++)
open import Arithmetic.Legendre using (excess; ≼⇒excess; excess⇒≼)

excess-++ : ∀ t xs ys → excess t (xs ++ ys) ≡ excess t xs + excess t ys
excess-++ t [] ys = PE.sym (ZP.+-identityˡ (excess t ys))
excess-++ t (x ∷ xs) ys = PE.trans (PE.cong (λ u → ((x - t) ⊔ 0ℤ) + u) (excess-++ t xs ys)) (PE.sym (ZP.+-assoc ((x - t) ⊔ 0ℤ) (excess t xs) (excess t ys)))

excess-↭ : ∀ t {xs ys} → xs ↭ ys → excess t xs ≡ excess t ys
excess-↭ t refl = PE.refl
excess-↭ t (prep x p) = PE.cong (λ u → ((x - t) ⊔ 0ℤ) + u) (excess-↭ t p)
excess-↭ t (swap {ys = zs} x y p) = PE.trans (PE.cong (λ u → ((x - t) ⊔ 0ℤ) + (((y - t) ⊔ 0ℤ) + u)) (excess-↭ t p)) (sw ((x - t) ⊔ 0ℤ) ((y - t) ⊔ 0ℤ) (excess t zs))
  where sw : ∀ a b c → a + (b + c) ≡ b + (a + c)
        sw = solve-∀
excess-↭ t (trans p q) = PE.trans (excess-↭ t p) (excess-↭ t q)

excess-⊕ : ∀ t a b → excess t (a ⊕ b) ≡ excess t a + excess t b
excess-⊕ t a b = PE.trans (excess-↭ t (S.sort-↭ (a ++ b))) (excess-++ t a b)

⊕-mono : ∀ {a b c d} → Decreasing a → Decreasing b → Decreasing c → Decreasing d →
         length a ≡ length b → length c ≡ length d → T a ≡ T b → T c ≡ T d →
         (∀ k → P k a ≤ᶻ P k b) → (∀ k → P k c ≤ᶻ P k d) → ∀ k → P k (a ⊕ c) ≤ᶻ P k (b ⊕ d)
⊕-mono {a} {b} {c} {d} da db dc dd lab lcd tab tcd pab pcd =
  excess⇒≼ (⊕-decreasing b d)
    (PE.trans (⊕-length a c) (PE.trans (PE.cong₂ ℕ._+_ lab lcd) (PE.sym (⊕-length b d))))
    (PE.trans (⊕-total a c) (PE.trans (PE.cong₂ _+_ tab tcd) (PE.sym (⊕-total b d))))
    (λ t → ZP.≤-trans (ZP.≤-reflexive (excess-⊕ t a c))
      (ZP.≤-trans (ZP.+-mono-≤ (≼⇒excess da lab pab t) (≼⇒excess dc lcd pcd t))
                  (ZP.≤-reflexive (PE.sym (excess-⊕ t b d)))))

private
  suc* : ∀ k s → + suc k * s ≡ s + + k * s
  suc* k s = PE.trans (PE.cong (_* s) (PE.sym (ZP.pos-+ 1 k))) (PE.trans (ZP.*-distribʳ-+ s (+ 1) (+ k)) (PE.cong (_+ + k * s) (ZP.*-identityˡ s)))

P-shift : ∀ s k xs → k ≤ₙ length xs → P k (map (_+ s) xs) ≡ P k xs + + k * s
P-shift s zero xs _ = PE.sym (PE.trans (PE.cong (λ u → P 0 xs + u) (ZP.*-zeroˡ s)) (ZP.+-identityʳ _))
P-shift s (suc k) (x ∷ xs) (s≤s le) =
  PE.trans (PE.cong (λ u → x + s + u) (P-shift s k xs le))
    (PE.trans (r x s (P k xs) (+ k * s)) (PE.cong (λ u → x + P k xs + u) (PE.sym (suc* k s))))
  where r : ∀ a b c d → a + b + (c + d) ≡ a + c + (b + d)
        r = solve-∀

shift-mono : ∀ s {a b} → length a ≡ length b → (∀ k → k ≤ₙ length a → P k a ≤ᶻ P k b) →
             ∀ k → k ≤ₙ length a → P k (map (_+ s) a) ≤ᶻ P k (map (_+ s) b)
shift-mono s {a} {b} len dom k le =
  ZP.≤-trans (ZP.≤-reflexive (P-shift s k a le))
    (ZP.≤-trans (ZP.+-monoˡ-≤ (+ k * s) (dom k le)) (ZP.≤-reflexive (PE.sym (P-shift s k b (PE.subst (k ≤ₙ_) len le)))))

P-scale : ∀ n k xs → P k (map (n *_) xs) ≡ n * P k xs
P-scale n zero xs = PE.sym (ZP.*-zeroʳ n)
P-scale n (suc k) [] = PE.sym (ZP.*-zeroʳ n)
P-scale n (suc k) (x ∷ xs) = PE.trans (PE.cong (λ u → n * x + u) (P-scale n k xs)) (PE.sym (ZP.*-distribˡ-+ n x (P k xs)))

scale-mono : ∀ n → 0ℤ ≤ᶻ n → ∀ {a b} → (∀ k → P k a ≤ᶻ P k b) → ∀ k → P k (map (n *_) a) ≤ᶻ P k (map (n *_) b)
scale-mono n n≥0 {a} {b} dom k =
  ZP.≤-trans (ZP.≤-reflexive (P-scale n k a))
    (ZP.≤-trans (ZP.*-monoˡ-≤-nonNeg n (dom k)) (ZP.≤-reflexive (PE.sym (P-scale n k b))))
  where instance _ = Data.Integer.Base.nonNegative n≥0
