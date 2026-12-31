{-# OPTIONS --safe --without-K #-}
-- K[X]/(g) has K-dimension deg g.
--
-- For a field K and a monic g of degree d, the remainder modulo g is a coordinate system on K[X] for congruence
-- modulo g (`monic-quotient`): F ≡ F′ mod g exactly when the remainders of F and F′ have the same coefficients
-- 0, …, d − 1, and these coefficients are K-linear and take every value in K^d. So K[X]/(g) ≅ K^d.
-- `associate-quotient` moves the result along associates, which covers every nonzero g over a field.
-- All laws of the remainder come from `Reduction.RemainderLaws` (uniqueness of the bounded remainder).
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Ch. IV §1, Theorem 1.1 (division algorithm);
--   S. Lang, Linear Algebra, 3rd ed., Springer, 1987, Ch. V §3 (dimension).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (∃)
open import Relation.Nullary using (¬_)
open import Relation.Nullary.Decidable using (Dec)
module Algebra.Polynomial.QuotientCoordinates {c ℓ} (K : CommutativeRing c ℓ)
  (zero? : ∀ a → Dec (CommutativeRing._≈_ K a (CommutativeRing.0# K)))
  (inv : ∀ a → ¬ (CommutativeRing._≈_ K a (CommutativeRing.0# K)) →
         ∃ λ b → CommutativeRing._≈_ K (CommutativeRing._*_ K a b) (CommutativeRing.1# K))
  (nz1 : ¬ (CommutativeRing._≈_ K (CommutativeRing.1# K) (CommutativeRing.0# K))) where

open import Level using (_⊔_)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ; fromℕ<)
open import Data.Fin.Properties using (toℕ-fromℕ<)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; length)
import Relation.Binary.PropositionalEquality as P
open CommutativeRing K using (Carrier; _≈_; _+_; _*_; 0#; 1#; refl; sym; trans)
open import Polynomial.ListRing K
open import Polynomial.ListTaylor K using (pow)
open import Polynomial.MixedRadixBasis K using (Monic)
open import Polynomial.UnitNodeVanishing K using (Lt)
open import Reduction.LengthBound K using (Lt-length)
open import Reduction.PowerRemainder K using (remainder; quotient; power-ideal; power-bounded)
import Reduction.RemainderLaws K as Laws
import Algebra.CoordinateSystem K zero? inv nz1 as CS
import Polynomial.IntegerSolver polyRing as S
private module PR = CommutativeRing polyRing

-- F ≡ F′ mod g.
Mod : Poly → Poly → Poly → Set (c ⊔ ℓ)
Mod g F F′ = ∃ λ x → F ≈ₚ F′ +ₚ g *ₚ x

open CS {V = Poly} _≈ₚ_ _+ₚ_ [] _·_ ≈-refl public using (Sys; relabel)

-- The polynomial with coefficients y₀, …, y_{k−1}.
tab : ∀ {k} → (Fin k → Carrier) → Poly
tab {zero} y = []
tab {suc k} y = y Fin.zero ∷ tab (λ i → y (Fin.suc i))

tab-length : ∀ {k} (y : Fin k → Carrier) → length (tab y) P.≡ k
tab-length {zero} y = P.refl
tab-length {suc k} y = P.cong suc (tab-length (λ i → y (Fin.suc i)))

coeff-tab : ∀ {k} (y : Fin k → Carrier) (s : Fin k) → coeff (tab y) (toℕ s) ≈ y s
coeff-tab y Fin.zero = refl
coeff-tab y (Fin.suc s) = coeff-tab (λ i → y (Fin.suc i)) s

-- Associates define the same congruence.
Mod-factor : ∀ {g g′ u F F′} → g ≈ₚ g′ *ₚ u → Mod g F F′ → Mod g′ F F′
Mod-factor {g} {g′} {u} {F} {F′} e (x , p) = u *ₚ x , ≈-trans p (+-cong ≈-refl
  (≈-trans (PR.*-congʳ e) (PR.*-assoc g′ u x)))

module _ {d : ℕ} (G : Poly) (monicG : Monic d G) where
  private
    rem quo : Poly → Poly
    rem = remainder G monicG 1
    quo = quotient G monicG 1
    H : Poly
    H = pow G 1
    ideal : ∀ F → F ≈ₚ ((quo F *ₚ H) +ₚ rem F)
    ideal = power-ideal G monicG 1
    d′ : 1 ℕ.* d P.≡ d
    d′ = NP.*-identityˡ d
    lt : ∀ F → Lt d (rem F)
    lt F = P.subst (λ k → Lt k (rem F)) (P.trans (power-bounded G monicG 1 F) d′) (Lt-length (rem F))
    H≈G : H ≈ₚ G
    H≈G = PR.*-identityʳ G

    -- rem F = rem F′ coefficientwise below d gives rem F ≈ₚ rem F′.
    rem-eq : ∀ F F′ → (∀ (s : Fin d) → coeff (rem F) (toℕ s) ≈ coeff (rem F′) (toℕ s)) → rem F ≈ₚ rem F′
    rem-eq F F′ h = coeffs λ n → go n (n NP.<? d)
      where
      open import Relation.Nullary using (yes; no)
      go : ∀ n → Relation.Nullary.Dec (n < d) → coeff (rem F) n ≈ coeff (rem F′) n
      go n (yes p) = P.subst (λ k → coeff (rem F) k ≈ coeff (rem F′) k) (toℕ-fromℕ< p) (h (fromℕ< p))
      go n (no ¬p) = trans (lt F n (NP.≮⇒≥ ¬p)) (sym (lt F′ n (NP.≮⇒≥ ¬p)))

  -- K[X]/(G) ≅ K^d through the coefficients of the remainder.
  monic-quotient : Sys (Mod G) d
  monic-quotient = record
    { coord = λ F s → coeff (rem F) (toℕ s)
    ; rel-≋ = λ {F} {F′} e → [] , ≈-trans e (≈-sym (≈-trans (+-cong ≈-refl (PR.zeroʳ G)) (+-identityʳₚ F′)))
    ; iff⇒ = λ {F} {F′} m s → at (iff⇒ m) (toℕ s)
    ; iff⇐ = λ {F} {F′} h → iff⇐ F F′ (rem-eq F F′ h)
    ; add = λ F F′ s → trans (at ((Laws.remainder-+ G monicG 1) F F′) (toℕ s)) (coeff-+ (rem F) (rem F′) (toℕ s))
    ; hom = λ F a s → trans (at ((Laws.remainder-· G monicG 1) a F) (toℕ s)) (coeff-· a (rem F) (toℕ s))
    ; onto = λ y → tab y , λ s → trans (at ((Laws.remainder-idem G monicG 1) {tab y} (P.subst (λ k → Lt k (tab y))
        (P.trans (tab-length y) (P.sym d′)) (Lt-length (tab y)))) (toℕ s)) (coeff-tab y s)
    }
    where
    iff⇒ : ∀ {F F′} → Mod G F F′ → rem F ≈ₚ rem F′
    iff⇒ {F} {F′} (x , p) = begin
      rem F                     ≈⟨ (Laws.remainder-cong G monicG 1) p ⟩
      rem (F′ +ₚ G *ₚ x)        ≈⟨ (Laws.remainder-+ G monicG 1) F′ (G *ₚ x) ⟩
      rem F′ +ₚ rem (G *ₚ x)    ≈⟨ +-cong ≈-refl (≈-trans ((Laws.remainder-cong G monicG 1) (≈-trans (PR.*-comm G x) (*-congʳ x (≈-sym H≈G)))) ((Laws.remainder-kill G monicG 1) x)) ⟩
      rem F′ +ₚ []              ≈⟨ +-identityʳₚ (rem F′) ⟩
      rem F′                    ∎
      where open import Relation.Binary.Reasoning.Setoid PR.setoid
    iff⇐ : ∀ F F′ → rem F ≈ₚ rem F′ → Mod G F F′
    iff⇐ F F′ e = (quo F +ₚ (-ₚ quo F′)) , (begin
      F                                              ≈⟨ ideal F ⟩
      quo F *ₚ H +ₚ rem F                             ≈⟨ +-cong ≈-refl e ⟩
      quo F *ₚ H +ₚ rem F′                            ≈⟨ S.solve 4 (λ q q′ h r → q :* h :+ r := (q′ :* h :+ r) :+ h :* (q :+ (:- q′))) ≈-refl (quo F) (quo F′) H (rem F′) ⟩
      (quo F′ *ₚ H +ₚ rem F′) +ₚ H *ₚ (quo F +ₚ (-ₚ quo F′))  ≈⟨ +-cong (≈-sym (ideal F′)) (PR.*-congʳ H≈G) ⟩
      F′ +ₚ G *ₚ (quo F +ₚ (-ₚ quo F′))              ∎)
      where
      open import Relation.Binary.Reasoning.Setoid PR.setoid
      open S using (_:=_; _:+_; _:*_; :-_)

-- Associates have the same quotient: if g and g′ divide each other, a coordinate system for one is one for the other.
associate-quotient : ∀ {g g′ u u′ len} → g ≈ₚ g′ *ₚ u → g′ ≈ₚ g *ₚ u′ → Sys (Mod g′) len → Sys (Mod g) len
associate-quotient {g} {g′} {u} {u′} e e′ = relabel (λ {F} {F′} → Mod-factor {g′} {g} {u′} {F} {F′} e′) (λ {F} {F′} → Mod-factor {g} {g′} {u} {F} {F′} e)
