{-# OPTIONS --safe --without-K #-}
-- The two ends of the exact-sequence sandwich are ordered: α ∗ β is majorized by α + β.
--
-- [BKF] §1.5.3 Lemma 6 sandwiches the invariants of the middle term of a short exact sequence,
--     inv A ∗ inv C  ≼  inv B  ≼  inv A + inv C,
-- where ∗ is sorted concatenation and + is componentwise addition after zero padding. This module proves
-- the purely numerical half: for nonnegative decreasing types α, β of a common length n,
--     α ⊕ β  is majorized by  (α + β) ++ 0ⁿ                                   (`sandwich-ordered`),
-- so the sandwich is never vacuous. Two facts drive it, split by the sign of the threshold:
--   * t ≥ 0: excess is additive under ⊕ (`SortedConcat`/`MajorizationClosure`), zero entries contribute
--     nothing (`excess-zeros`), and the hinge is superadditive on nonnegative entries (`hinge-super`),
--     giving excess t α + excess t β ≤ excess t (α + β) (`excess-sum`);
--   * t ≤ 0: every entry of a nonnegative list exceeds t, so excess t γ = deg γ − |γ|·t (`excess-neg`),
--     and both sides have the same length and degree, hence equal excess.
-- Nonnegativity is necessary: for α = β = (0) and t = −1 the hinge inequality fails (2 ≰ 1), which is why
-- [BKF] works in Γ^∞_{+,≥}. The algebraic statement for modules is not proved here.
module Arithmetic.TypeSandwich where

open import Data.List.Base using (List; []; _∷_; _++_; length; replicate; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Linked using (Linked; []; [-]; _∷_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (All-resp-↭)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_≤_ to _≤ₙ_; _+_ to _+ₙ_)
open import Data.Nat.Properties using (suc-injective; +-comm)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; _*_; _⊔_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Base
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (P; T; length-++; T-++)
open import Arithmetic.Legendre using (excess; excess⇒≼)
open import Arithmetic.SortedConcat using (Decreasing; _⊕_; ⊕-decreasing; ⊕-length; ⊕-total; module S)
open import Arithmetic.MajorizationClosure using (excess-++; excess-↭; excess-⊕)
open import Arithmetic.AbelMajorization using (sum2; length-sum2; sum2-decreasing)

Nonneg : List ℤ → Set
Nonneg = All (0ℤ ≤ᶻ_)

------------------------------------------------------------------------
-- Degrees and nonnegativity under the two operations

T-sum2 : ∀ a b → length a ≡ length b → T (sum2 a b) ≡ T a + T b
T-sum2 [] [] _ = PE.sym (ZP.+-identityˡ 0ℤ)
T-sum2 (x ∷ a) (y ∷ b) l =
  PE.trans (PE.cong (λ u → x + y + u) (T-sum2 a b (suc-injective l))) (shuffle x y (T a) (T b))
  where shuffle : ∀ p q r s → p + q + (r + s) ≡ p + r + (q + s)
        shuffle = solve-∀

nonneg-sum2 : ∀ a b → Nonneg a → Nonneg b → Nonneg (sum2 a b)
nonneg-sum2 [] [] _ _ = []
nonneg-sum2 [] (y ∷ b) _ _ = []
nonneg-sum2 (x ∷ a) [] _ _ = []
nonneg-sum2 (x ∷ a) (y ∷ b) (hx ∷ na) (hy ∷ nb) =
  PE.subst (_≤ᶻ x + y) (ZP.+-identityʳ 0ℤ) (ZP.+-mono-≤ hx hy) ∷ nonneg-sum2 a b na nb

zeros : ℕ → List ℤ
zeros n = replicate n 0ℤ

length-zeros : ∀ n → length (zeros n) ≡ n
length-zeros zero = PE.refl
length-zeros (suc n) = PE.cong suc (length-zeros n)

T-zeros : ∀ n → T (zeros n) ≡ 0ℤ
T-zeros zero = PE.refl
T-zeros (suc n) = PE.trans (ZP.+-identityˡ (T (zeros n))) (T-zeros n)

nonneg-zeros : ∀ n → Nonneg (zeros n)
nonneg-zeros zero = []
nonneg-zeros (suc n) = ZP.≤-refl ∷ nonneg-zeros n

nonneg-++ : ∀ {a b} → Nonneg a → Nonneg b → Nonneg (a ++ b)
nonneg-++ [] nb = nb
nonneg-++ (h ∷ na) nb = h ∷ nonneg-++ na nb

nonneg-⊕ : ∀ a b → Nonneg a → Nonneg b → Nonneg (a ⊕ b)
nonneg-⊕ a b na nb = All-resp-↭ (↭-sym (S.sort-↭ (a ++ b))) (nonneg-++ na nb)

------------------------------------------------------------------------
-- Excess at a nonpositive threshold, and at zero entries

excess-neg : ∀ t xs → t ≤ᶻ 0ℤ → Nonneg xs → excess t xs ≡ T xs - (+ length xs) * t
excess-neg t [] _ [] = PE.sym (PE.trans (PE.cong (λ u → 0ℤ - u) (ZP.*-zeroˡ t)) PE.refl)
excess-neg t (x ∷ xs) t≤0 (0≤x ∷ nn) =
  PE.trans (PE.cong₂ _+_ (ZP.i≥j⇒i⊔j≡i 0≤x-t) (excess-neg t xs t≤0 nn)) (PE.trans (regroup x t (T xs) ((+ length xs) * t)) (PE.cong (λ u → x + T xs - u) (PE.sym suc*)))
  where
  0≤x-t : 0ℤ ≤ᶻ x - t
  0≤x-t = ZP.i≤j⇒0≤j-i (ZP.≤-trans t≤0 0≤x)
  suc* : (+ suc (length xs)) * t ≡ t + (+ length xs) * t
  suc* = PE.trans (PE.cong (_* t) (PE.sym (ZP.pos-+ 1 (length xs)))) (PE.trans (ZP.*-distribʳ-+ t (+ 1) (+ length xs)) (PE.cong (_+ (+ length xs) * t) (ZP.*-identityˡ t)))
  regroup : ∀ p q r s → (p - q) + (r - s) ≡ p + r - (q + s)
  regroup = solve-∀

excess-zeros : ∀ t n → 0ℤ ≤ᶻ t → excess t (zeros n) ≡ 0ℤ
excess-zeros t zero _ = PE.refl
excess-zeros t (suc n) 0≤t = PE.trans (PE.cong₂ _+_ (ZP.i≤j⇒i⊔j≡j (ZP.i≤j⇒i-j≤0 0≤t)) (excess-zeros t n 0≤t)) PE.refl

------------------------------------------------------------------------
-- Superadditivity of the hinge on nonnegative entries

hinge-super : ∀ t x y → 0ℤ ≤ᶻ t → 0ℤ ≤ᶻ x → 0ℤ ≤ᶻ y →
              ((x - t) ⊔ 0ℤ) + ((y - t) ⊔ 0ℤ) ≤ᶻ ((x + y - t) ⊔ 0ℤ)
hinge-super t x y 0≤t 0≤x 0≤y with x ZP.≤? t | y ZP.≤? t
... | yes x≤t | yes y≤t = PE.subst (_≤ᶻ ((x + y - t) ⊔ 0ℤ)) (PE.sym both-zero) (ZP.i≤j⊔i (x + y - t) 0ℤ)
  where
  both-zero : ((x - t) ⊔ 0ℤ) + ((y - t) ⊔ 0ℤ) ≡ 0ℤ
  both-zero = PE.cong₂ _+_ (ZP.i≤j⇒i⊔j≡j (ZP.i≤j⇒i-j≤0 x≤t)) (ZP.i≤j⇒i⊔j≡j (ZP.i≤j⇒i-j≤0 y≤t))
... | yes x≤t | no t<y = ZP.≤-trans (ZP.≤-reflexive left) (ZP.≤-trans bound (ZP.i≤i⊔j (x + y - t) 0ℤ))
  where
  t≤y = ZP.<⇒≤ (ZP.≰⇒> t<y)
  left : ((x - t) ⊔ 0ℤ) + ((y - t) ⊔ 0ℤ) ≡ y - t
  left = PE.trans (PE.cong₂ _+_ (ZP.i≤j⇒i⊔j≡j (ZP.i≤j⇒i-j≤0 x≤t)) (ZP.i≥j⇒i⊔j≡i (ZP.i≤j⇒0≤j-i t≤y))) (ZP.+-identityˡ (y - t))
  bound : y - t ≤ᶻ x + y - t
  bound = ZP.+-monoˡ-≤ (- t) (PE.subst (_≤ᶻ x + y) (ZP.+-identityˡ y) (ZP.+-monoˡ-≤ y 0≤x))
    where open import Data.Integer.Base using (-_)
... | no t<x | yes y≤t = ZP.≤-trans (ZP.≤-reflexive left) (ZP.≤-trans bound (ZP.i≤i⊔j (x + y - t) 0ℤ))
  where
  t≤x = ZP.<⇒≤ (ZP.≰⇒> t<x)
  left : ((x - t) ⊔ 0ℤ) + ((y - t) ⊔ 0ℤ) ≡ x - t
  left = PE.trans (PE.cong₂ _+_ (ZP.i≥j⇒i⊔j≡i (ZP.i≤j⇒0≤j-i t≤x)) (ZP.i≤j⇒i⊔j≡j (ZP.i≤j⇒i-j≤0 y≤t))) (ZP.+-identityʳ (x - t))
  bound : x - t ≤ᶻ x + y - t
  bound = ZP.+-monoˡ-≤ (- t) (PE.subst (_≤ᶻ x + y) (ZP.+-identityʳ x) (ZP.+-monoʳ-≤ x 0≤y))
    where open import Data.Integer.Base using (-_)
... | no t<x | no t<y = ZP.≤-trans (ZP.≤-reflexive left) (ZP.≤-trans bound (ZP.i≤i⊔j (x + y - t) 0ℤ))
  where
  t≤x = ZP.<⇒≤ (ZP.≰⇒> t<x)
  t≤y = ZP.<⇒≤ (ZP.≰⇒> t<y)
  left : ((x - t) ⊔ 0ℤ) + ((y - t) ⊔ 0ℤ) ≡ (x - t) + (y - t)
  left = PE.cong₂ _+_ (ZP.i≥j⇒i⊔j≡i (ZP.i≤j⇒0≤j-i t≤x)) (ZP.i≥j⇒i⊔j≡i (ZP.i≤j⇒0≤j-i t≤y))
  bound : (x - t) + (y - t) ≤ᶻ x + y - t
  bound = ZP.≤-trans (ZP.≤-reflexive (split x y t))
            (ZP.≤-trans (ZP.+-monoʳ-≤ (x + y - t) (ZP.neg-mono-≤ 0≤t)) (ZP.≤-reflexive (ZP.+-identityʳ (x + y - t))))
    where
    open import Data.Integer.Base using (-_)
    split : ∀ p q r → (p - r) + (q - r) ≡ (p + q - r) + (- r)
    split = solve-∀

excess-sum : ∀ t a b → 0ℤ ≤ᶻ t → length a ≡ length b → Nonneg a → Nonneg b →
             excess t a + excess t b ≤ᶻ excess t (sum2 a b)
excess-sum t [] [] _ _ _ _ = ZP.≤-reflexive (ZP.+-identityˡ 0ℤ)
excess-sum t (x ∷ a) (y ∷ b) 0≤t l (0≤x ∷ na) (0≤y ∷ nb) =
  ZP.≤-trans (ZP.≤-reflexive (shuffle ((x - t) ⊔ 0ℤ) (excess t a) ((y - t) ⊔ 0ℤ) (excess t b)))
    (ZP.+-mono-≤ (hinge-super t x y 0≤t 0≤x 0≤y) (excess-sum t a b 0≤t (suc-injective l) na nb))
  where shuffle : ∀ p q r s → p + q + (r + s) ≡ p + r + (q + s)
        shuffle = solve-∀

------------------------------------------------------------------------
-- Zero padding keeps a nonnegative type decreasing

dec-zeros : ∀ n → Decreasing (zeros n)
dec-zeros zero = []
dec-zeros (suc zero) = [-]
dec-zeros (suc (suc n)) = ZP.≤-refl ∷ dec-zeros (suc n)

dec-++-zeros : ∀ xs n → Decreasing xs → Nonneg xs → Decreasing (xs ++ zeros n)
dec-++-zeros [] n _ _ = dec-zeros n
dec-++-zeros (x ∷ []) zero _ _ = [-]
dec-++-zeros (x ∷ []) (suc n) _ (0≤x ∷ _) = 0≤x ∷ dec-zeros (suc n)
dec-++-zeros (x ∷ y ∷ xs) n (y≤x ∷ d) (_ ∷ nn) = y≤x ∷ dec-++-zeros (y ∷ xs) n d nn

------------------------------------------------------------------------
-- The sandwich ends are ordered

module _ (a b : List ℤ) (l : length a ≡ length b)
         (da : Decreasing a) (db : Decreasing b) (na : Nonneg a) (nb : Nonneg b) where

  private
    n = length a
    rhs = sum2 a b ++ zeros n

    len-rhs : length rhs ≡ n +ₙ n
    len-rhs = PE.trans (length-++ (sum2 a b) (zeros n)) (PE.cong₂ ℕ._+_ (length-sum2 a b l) (length-zeros n))

    len-lhs : length (a ⊕ b) ≡ n +ₙ n
    len-lhs = PE.trans (⊕-length a b) (PE.cong (n +ₙ_) (PE.sym l))

    tot-rhs : T rhs ≡ T a + T b
    tot-rhs = PE.trans (T-++ (sum2 a b) (zeros n)) (PE.trans (PE.cong₂ _+_ (T-sum2 a b l) (T-zeros n)) (ZP.+-identityʳ (T a + T b)))

    nonneg-rhs : Nonneg rhs
    nonneg-rhs = nonneg-++ (nonneg-sum2 a b na nb) (nonneg-zeros n)

  sandwich-lengths : length (a ⊕ b) ≡ length rhs
  sandwich-lengths = PE.trans len-lhs (PE.sym len-rhs)

  sandwich-totals : T (a ⊕ b) ≡ T rhs
  sandwich-totals = PE.trans (⊕-total a b) (PE.sym tot-rhs)

  sandwich-excess : ∀ t → excess t (a ⊕ b) ≤ᶻ excess t rhs
  sandwich-excess t with ZP.≤-total 0ℤ t
  ... | inj₁ 0≤t = ZP.≤-trans (ZP.≤-reflexive (excess-⊕ t a b))
                     (ZP.≤-trans (excess-sum t a b 0≤t l na nb)
                       (ZP.≤-reflexive (PE.trans (PE.sym (ZP.+-identityʳ (excess t (sum2 a b))))
                         (PE.trans (PE.cong (λ u → excess t (sum2 a b) + u) (PE.sym (excess-zeros t n 0≤t)))
                                   (PE.sym (excess-++ t (sum2 a b) (zeros n)))))))
  ... | inj₂ t≤0 = ZP.≤-reflexive
        (PE.trans (excess-neg t (a ⊕ b) t≤0 (nonneg-⊕ a b na nb))
        (PE.trans (PE.cong₂ _-_ sandwich-totals (PE.cong (λ u → (+ u) * t) sandwich-lengths))
                  (PE.sym (excess-neg t rhs t≤0 nonneg-rhs))))

  -- α ∗ β is majorized by α + β, zero-padded to the same length.
  sandwich-ordered : ∀ k → P k (a ⊕ b) ≤ᶻ P k rhs
  sandwich-ordered = excess⇒≼ (dec-++-zeros (sum2 a b) n (sum2-decreasing a b l da db) (nonneg-sum2 a b na nb))
                       sandwich-lengths sandwich-totals sandwich-excess
