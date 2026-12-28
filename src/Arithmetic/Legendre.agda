{-# OPTIONS --safe --without-K #-}
-- Finite Legendre duality between prefix sums and cumulative excess of a type.
--
-- For an integer list γ, put excess t γ = Σᵢ max(γᵢ − t, 0). For every list and every k ≤ length γ,
--   P k γ − k·t ≤ excess t γ                                           (`excess-upper`)
-- and for decreasing γ both bounds are attained:
--   excess t γ = max_k (P k γ − k·t)      (`legendre-max`: some k ≤ length γ attains it),
--   P k γ      = min_t (excess t γ + k·t)  (`legendre-min`: for 1 ≤ k ≤ length γ the minimum is attained
--                                           at an entry t of γ, so finitely many breakpoints suffice).
-- Both come from `cut-excess`: if the first k entries are ≥ t and the rest ≤ t, excess t γ = P k γ − k·t.
-- Consequence (`≼⇔excess`): for decreasing b with length a = length b and T a = T b,
--   (∀ k, P k a ≤ P k b)  ⇔  (∀ t, excess t a ≤ excess t b);  only b needs to be decreasing for ⇐,
-- and the forward direction needs a decreasing.
-- Reference: Cornut–Peche Irissarry §1.5.1 (types and their polygons); the identities are the discrete
-- Legendre transform between a concave polygon and its excess function (e.g. Marshall–Olkin–Arnold,
-- Inequalities: Theory of Majorization, 2nd ed., Ch. 1, Prop. 4.B.3 for the excess criterion).
module Arithmetic.Legendre where

open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.AllPairs using (AllPairs; []; _∷_)
open import Data.List.Relation.Unary.Linked.Properties using (Linked⇒AllPairs)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; z≤n; s≤s) renaming (_≤_ to _≤ₙ_)
open import Data.Nat.Properties using () renaming (_≤?_ to _≤?ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; -_; _*_; _⊔_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Arithmetic.Majorization using (P; T)
open import Arithmetic.SortedConcat using (Decreasing)

excess : ℤ → List ℤ → ℤ
excess t [] = 0ℤ
excess t (x ∷ xs) = ((x - t) ⊔ 0ℤ) + excess t xs

private
  k* : ℕ → ℤ → ℤ
  k* k t = + k * t

  suc* : ∀ k t → + suc k * t ≡ t + + k * t
  suc* k t = PE.trans (PE.cong (_* t) (PE.sym (ZP.pos-+ 1 k))) (PE.trans (ZP.*-distribʳ-+ t (+ 1) (+ k)) (PE.cong (_+ + k * t) (ZP.*-identityˡ t)))

excess-nonneg : ∀ t xs → 0ℤ ≤ᶻ excess t xs
excess-nonneg t [] = ZP.≤-refl
excess-nonneg t (x ∷ xs) = ZP.+-mono-≤ (ZP.i≤j⊔i (x - t) 0ℤ) (excess-nonneg t xs)

excess-upper : ∀ t k xs → k ≤ₙ length xs → P k xs - + k * t ≤ᶻ excess t xs
excess-upper t zero xs _ = ZP.≤-trans (ZP.≤-reflexive (lem (P 0 xs))) (excess-nonneg t xs)
  where lem : ∀ a → a - + 0 * t ≡ a
        lem a = PE.trans (PE.cong (λ u → a - u) (ZP.*-zeroˡ t)) (ZP.+-identityʳ a)
excess-upper t (suc k) (x ∷ xs) (s≤s k≤) =
  ZP.≤-trans (ZP.≤-reflexive eq) (ZP.+-mono-≤ (ZP.i≤i⊔j (x - t) 0ℤ) (excess-upper t k xs k≤))
  where
  eq : x + P k xs - + suc k * t ≡ (x - t) + (P k xs - + k * t)
  eq = PE.trans (PE.cong (λ u → x + P k xs - u) (suc* k t)) (r x (P k xs) t (+ k * t))
    where r : ∀ a b c d → a + b - (c + d) ≡ (a - c) + (b - d)
          r = solve-∀

-- A cut at t: the first k entries are ≥ t, the remaining ones ≤ t.
data Cut (t : ℤ) : ℕ → List ℤ → Set where
  below : ∀ {xs} → All (_≤ᶻ t) xs → Cut t 0 xs
  above : ∀ {k x xs} → t ≤ᶻ x → Cut t k xs → Cut t (suc k) (x ∷ xs)

cut-length : ∀ {t k xs} → Cut t k xs → k ≤ₙ length xs
cut-length (below _) = z≤n
cut-length (above _ c) = s≤s (cut-length c)

private
  excess-below : ∀ {t xs} → All (_≤ᶻ t) xs → excess t xs ≡ 0ℤ
  excess-below [] = PE.refl
  excess-below {t} (x≤t ∷ a) = PE.trans (PE.cong₂ _+_ (ZP.i≤j⇒i⊔j≡j (ZP.i≤j⇒i-j≤0 x≤t)) (excess-below a)) PE.refl

cut-excess : ∀ {t k xs} → Cut t k xs → excess t xs ≡ P k xs - + k * t
cut-excess {t} (below {xs} a) = PE.trans (excess-below a) (PE.sym (PE.trans (PE.cong (λ u → P 0 xs - u) (ZP.*-zeroˡ t)) PE.refl))
cut-excess {t} (above {k} {x} {xs} t≤x c) =
  PE.trans (PE.cong₂ _+_ (ZP.i≥j⇒i⊔j≡i (ZP.i≤j⇒0≤j-i t≤x)) (cut-excess c))
    (PE.sym (PE.trans (PE.cong (λ u → x + P k xs - u) (suc* k t)) (r x (P k xs) t (+ k * t))))
  where r : ∀ a b c d → a + b - (c + d) ≡ (a - c) + (b - d)
        r = solve-∀

-- Decreasing lists in all-pairs form: every later entry is ≤ each earlier one.
private
  Desc : List ℤ → Set
  Desc = AllPairs (λ x y → y ≤ᶻ x)

  desc : ∀ {xs} → Decreasing xs → Desc xs
  desc = Linked⇒AllPairs (λ y≤x z≤y → ZP.≤-trans z≤y y≤x)

  all-trans : ∀ {x t xs} → x ≤ᶻ t → All (_≤ᶻ x) xs → All (_≤ᶻ t) xs
  all-trans x≤t [] = []
  all-trans x≤t (h ∷ a) = ZP.≤-trans h x≤t ∷ all-trans x≤t a

  cut-exists : ∀ {xs} → Desc xs → ∀ t → Σ ℕ λ k → Cut t k xs
  cut-exists [] t = 0 , below []
  cut-exists {x ∷ xs} (ax ∷ d) t with t ZP.≤? x
  ... | yes t≤x = let (k , c) = cut-exists d t in suc k , above t≤x c
  ... | no t≰x = 0 , below (ZP.<⇒≤ (ZP.≰⇒> t≰x) ∷ all-trans (ZP.<⇒≤ (ZP.≰⇒> t≰x)) ax)

  cut-at : ∀ {xs} → Desc xs → ∀ k → suc k ≤ₙ length xs → Σ ℤ λ t → t ∈ xs × Cut t (suc k) xs
  cut-at {x ∷ xs} (ax ∷ d) zero _ = x , here PE.refl , above ZP.≤-refl (below ax)
  cut-at {x ∷ xs} (ax ∷ d) (suc k) (s≤s le) with cut-at d k le
  ... | t , t∈ , c = t , there t∈ , above (entry ax t∈) c
    where
    entry : ∀ {ys y} → All (_≤ᶻ x) ys → y ∈ ys → y ≤ᶻ x
    entry (h ∷ _) (here PE.refl) = h
    entry (_ ∷ a) (there m) = entry a m

legendre-max : ∀ {xs} → Decreasing xs → ∀ t → Σ ℕ λ k → k ≤ₙ length xs × P k xs - + k * t ≡ excess t xs
legendre-max dx t with cut-exists (desc dx) t
... | k , c = k , cut-length c , PE.sym (cut-excess c)

legendre-min-upper : ∀ t k xs → k ≤ₙ length xs → P k xs ≤ᶻ excess t xs + + k * t
legendre-min-upper t k xs le =
  ZP.≤-trans (ZP.≤-reflexive (PE.sym (r (P k xs) (+ k * t)))) (ZP.+-monoˡ-≤ (+ k * t) (excess-upper t k xs le))
  where r : ∀ a b → a - b + b ≡ a
        r = solve-∀

legendre-min : ∀ {xs} → Decreasing xs → ∀ k → suc k ≤ₙ length xs →
               Σ ℤ λ t → t ∈ xs × P (suc k) xs ≡ excess t xs + + suc k * t
legendre-min dx k le with cut-at (desc dx) k le
... | t , t∈ , c = t , t∈ , PE.sym (PE.trans (PE.cong (_+ + suc k * t) (cut-excess c)) (r _ _))
  where r : ∀ a b → a - b + b ≡ a
        r = solve-∀

P-full : ∀ k xs → length xs ≤ₙ k → P k xs ≡ T xs
P-full zero [] _ = PE.refl
P-full (suc k) [] _ = PE.refl
P-full (suc k) (x ∷ xs) (s≤s le) = PE.cong (λ u → x + u) (P-full k xs le)

≼⇒excess : ∀ {a b} → Decreasing a → length a ≡ length b → (∀ k → P k a ≤ᶻ P k b) →
           ∀ t → excess t a ≤ᶻ excess t b
≼⇒excess {a} {b} da len dom t with legendre-max da t
... | k , k≤ , eq = ZP.≤-trans (ZP.≤-reflexive (PE.sym eq))
                      (ZP.≤-trans (ZP.+-monoˡ-≤ (- (+ k * t)) (dom k))
                                  (excess-upper t k b (PE.subst (k ≤ₙ_) len k≤)))

excess⇒≼ : ∀ {a b} → Decreasing b → length a ≡ length b → T a ≡ T b →
           (∀ t → excess t a ≤ᶻ excess t b) → ∀ k → P k a ≤ᶻ P k b
excess⇒≼ db len tot dom zero = ZP.≤-refl
excess⇒≼ {a} {b} db len tot dom (suc k) with suc k ≤?ₙ length b
... | yes le with legendre-min db k le
...   | t , _ , eq = ZP.≤-trans (legendre-min-upper t (suc k) a (PE.subst (suc k ≤ₙ_) (PE.sym len) le))
                       (ZP.≤-trans (ZP.+-monoˡ-≤ (+ suc k * t) (dom t)) (ZP.≤-reflexive (PE.sym eq)))
excess⇒≼ {a} {b} db len tot dom (suc k) | no gt =
  ZP.≤-reflexive (PE.trans (P-full (suc k) a (PE.subst (_≤ₙ suc k) (PE.sym len) lb))
                 (PE.trans tot (PE.sym (P-full (suc k) b lb))))
  where
  open import Data.Nat.Properties using (≰⇒>; <⇒≤)
  lb : length b ≤ₙ suc k
  lb = <⇒≤ (≰⇒> gt)
