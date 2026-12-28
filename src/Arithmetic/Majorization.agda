{-# OPTIONS --safe --without-K #-}
-- Majorization of signed types and its behaviour under opposition.
--
-- A signed type is a list of integers (read as a decreasing sequence by the caller). With prefix sums
-- P k xs (sum of the first k entries) and total T xs, put
--     a ≼ b   iff   length a = length b, T a = T b and P k a ≤ P k b for all k
-- (b majorizes a: its partial sums are larger at equal total). Results:
--   `excess-tail`   for equal totals, P k a ≤ P k b  iff  the tail sums satisfy  T (drop k a) ≥ T (drop k b)
--                   (cumulative excess in prefix or in suffix form);
--   `opp`           opposition (reverse and negate), which turns a decreasing type into a decreasing type;
--   `opp-prefix`    for j + k = length a:  P k (opp a) = P j a − T a;
--   `opp-≼`         a ≼ b ⇒ opp a ≼ opp b.
-- Reference: Cornut–Peche Irissarry, §1.5 (types, majorization and opposition of integer sequences);
-- the finite combinatorics here is elementary and does not use their Hodge–Pink setting.
module Arithmetic.Majorization where

open import Data.List.Base using (List; []; _∷_; _++_; length; drop; foldr; map; reverse)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc) renaming (_+_ to _+ₙ_; _≤_ to _≤ₙ_)
open import Data.Integer.Base using (ℤ; +_; _+_; _-_; -_; 0ℤ) renaming (_≤_ to _≤ᶻ_)
open import Data.Nat.Properties as ℕP using (+-comm; m≤n+m; suc-injective; ≤-total; m≤n⇒∃[o]m+o≡n)
open import Data.Integer.Properties as ℤP using (≤-trans; ≤-reflexive; +-mono-≤; i≤j⇒0≤j-i; 0≤i-j⇒j≤i)
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)

P : ℕ → List ℤ → ℤ
P zero _ = 0ℤ
P (suc k) [] = 0ℤ
P (suc k) (x ∷ xs) = x + P k xs

T : List ℤ → ℤ
T = foldr _+_ 0ℤ

-- prefix + suffix = total
split : ∀ k xs → P k xs + T (drop k xs) ≡ T xs
split zero xs = ℤP.+-identityˡ _
split (suc k) [] = PE.refl
split (suc k) (x ∷ xs) = PE.trans (assoc x (P k xs) (T (drop k xs))) (PE.cong (λ t → x + t) (split k xs))
  where assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
        assoc = solve-∀

_≼_ : List ℤ → List ℤ → Set
a ≼ b = length a ≡ length b × T a ≡ T b × ∀ k → P k a ≤ᶻ P k b

private
  diff : ∀ pa ta pb tb → pa + ta ≡ pb + tb → pb - pa ≡ ta - tb
  diff pa ta pb tb e = PE.trans (PE.sym (r₂ pa pb tb)) (PE.trans (PE.cong (λ t → (t - pa) - tb) (PE.sym e)) (r₃ pa ta tb))
    where
    r₂ : ∀ x y z → ((y + z) - x) - z ≡ y - x
    r₂ = solve-∀
    r₃ : ∀ x y z → (((x + y)) - x) - z ≡ y - z
    r₃ = solve-∀

excess-tail : ∀ {a b} → T a ≡ T b → ∀ k → (P k a ≤ᶻ P k b → T (drop k b) ≤ᶻ T (drop k a))
                                              × (T (drop k b) ≤ᶻ T (drop k a) → P k a ≤ᶻ P k b)
excess-tail {a} {b} eq k = fwd , bwd
  where
  key : P k a + T (drop k a) ≡ P k b + T (drop k b)
  key = PE.trans (split k a) (PE.trans eq (PE.sym (split k b)))
  d : P k b - P k a ≡ T (drop k a) - T (drop k b)
  d = diff (P k a) (T (drop k a)) (P k b) (T (drop k b)) key
  fwd : P k a ≤ᶻ P k b → T (drop k b) ≤ᶻ T (drop k a)
  fwd h = 0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) d (i≤j⇒0≤j-i h))
  bwd : T (drop k b) ≤ᶻ T (drop k a) → P k a ≤ᶻ P k b
  bwd h = 0≤i-j⇒j≤i (PE.subst (0ℤ ≤ᶻ_) (PE.sym d) (i≤j⇒0≤j-i h))

------------------------------------------------------------------------
-- Opposition: reverse and negate.

opp : List ℤ → List ℤ
opp [] = []
opp (x ∷ xs) = opp xs ++ (- x) ∷ []

length-++ : ∀ (ys zs : List ℤ) → length (ys ++ zs) ≡ length ys +ₙ length zs
length-++ [] zs = PE.refl
length-++ (y ∷ ys) zs = PE.cong suc (length-++ ys zs)

length-opp : ∀ xs → length (opp xs) ≡ length xs
length-opp [] = PE.refl
length-opp (x ∷ xs) = PE.trans (length-++ (opp xs) ((- x) ∷ [])) (PE.trans (ℕP.+-comm (length (opp xs)) 1) (PE.cong suc (length-opp xs)))

T-++ : ∀ xs ys → T (xs ++ ys) ≡ T xs + T ys
T-++ [] ys = PE.sym (ℤP.+-identityˡ _)
T-++ (x ∷ xs) ys = PE.trans (PE.cong (λ t → x + t) (T-++ xs ys)) (PE.sym (assoc x (T xs) (T ys)))
  where assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
        assoc = solve-∀

T-opp : ∀ xs → T (opp xs) ≡ - T xs
T-opp [] = PE.refl
T-opp (x ∷ xs) = PE.trans (T-++ (opp xs) ((- x) ∷ [])) (PE.trans (PE.cong₂ _+_ (T-opp xs) (ℤP.+-identityʳ (- x))) (r x (T xs)))
  where r : ∀ a b → - b + - a ≡ - (a + b)
        r = solve-∀

-- over-long prefixes are the total
P-over : ∀ ys k → length ys ≤ₙ k → P k ys ≡ T ys
P-over [] zero _ = PE.refl
P-over [] (suc k) _ = PE.refl
P-over (y ∷ ys) (suc k) (ℕ.s≤s h) = PE.cong (λ t → y + t) (P-over ys k h)

-- short prefixes of an append
P-++ˡ : ∀ k ys zs → k ≤ₙ length ys → P k (ys ++ zs) ≡ P k ys
P-++ˡ zero ys zs _ = PE.refl
P-++ˡ (suc k) (y ∷ ys) zs (ℕ.s≤s h) = PE.cong (λ t → y + t) (P-++ˡ k ys zs h)

-- prefix past the first block
P-++ʳ : ∀ ys zs k → P (length ys +ₙ k) (ys ++ zs) ≡ T ys + P k zs
P-++ʳ [] zs k = PE.sym (ℤP.+-identityˡ _)
P-++ʳ (y ∷ ys) zs k = PE.trans (PE.cong (λ t → y + t) (P-++ʳ ys zs k)) (PE.sym (assoc y (T ys) (P k zs)))
  where assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
        assoc = solve-∀

P-snoc : ∀ ys z → P (suc (length ys)) (ys ++ z ∷ []) ≡ T ys + z
P-snoc [] z = PE.trans (ℤP.+-identityʳ z) (PE.sym (ℤP.+-identityˡ z))
P-snoc (y ∷ ys) z = PE.trans (PE.cong (λ t → y + t) (P-snoc ys z)) (PE.sym (assoc y (T ys) z))
  where assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
        assoc = solve-∀

opp-prefix : ∀ a j k → j +ₙ k ≡ length a → P k (opp a) ≡ P j a - T a
opp-prefix [] zero zero _ = PE.refl
opp-prefix (x ∷ xs) zero k e =
  PE.trans (PE.cong (λ m → P m (opp xs ++ (- x) ∷ [])) e)
    (PE.trans (PE.cong (λ m → P (suc m) (opp xs ++ (- x) ∷ [])) (PE.sym (length-opp xs)))
      (PE.trans (P-snoc (opp xs) (- x))
        (PE.trans (PE.cong (λ t → t + - x) (T-opp xs)) (r x (T xs)))))
  where
  r : ∀ a b → - b + - a ≡ 0ℤ - (a + b)
  r = solve-∀
opp-prefix (x ∷ xs) (suc j) k e =
  PE.trans (P-++ˡ k (opp xs) ((- x) ∷ []) (ℕP.≤-trans (ℕP.m≤n+m k j) (ℕP.≤-reflexive (PE.sym (PE.trans (length-opp xs) (PE.sym (ℕP.suc-injective e))))) ))
    (PE.trans (opp-prefix xs j k (ℕP.suc-injective e)) (r x (P j xs) (T xs)))
  where r : ∀ a p t → p - t ≡ (a + p) - (a + t)
        r = solve-∀

-- Opposition preserves majorization.
opp-≼ : ∀ {a b} → a ≼ b → opp a ≼ opp b
opp-≼ {a} {b} (len , tot , pre) = len′ , tot′ , pre′
  where
  len′ : length (opp a) ≡ length (opp b)
  len′ = PE.trans (length-opp a) (PE.trans len (PE.sym (length-opp b)))
  tot′ : T (opp a) ≡ T (opp b)
  tot′ = PE.trans (T-opp a) (PE.trans (PE.cong -_ tot) (PE.sym (T-opp b)))
  pre′ : ∀ k → P k (opp a) ≤ᶻ P k (opp b)
  pre′ k with ℕP.≤-total (length a) k
  ... | inj₁ n≤k = ≤-reflexive (PE.trans (P-over (opp a) k (ℕP.≤-trans (ℕP.≤-reflexive (length-opp a)) n≤k))
                      (PE.trans tot′ (PE.sym (P-over (opp b) k (ℕP.≤-trans (ℕP.≤-reflexive (PE.trans (length-opp b) (PE.sym len))) n≤k)))))
  ... | inj₂ k≤n with ℕP.m≤n⇒∃[o]m+o≡n k≤n
  ...   | j , kj≡n = PE.subst₂ _≤ᶻ_ (PE.sym (opp-prefix a j k (PE.trans (ℕP.+-comm j k) kj≡n)))
                        (PE.sym (opp-prefix b j k (PE.trans (ℕP.+-comm j k) (PE.trans kj≡n len))))
                        (+-mono-≤ (pre j) (≤-reflexive (PE.cong -_ tot)))

-- Example: opposition reverses and negates a decreasing type.
private
  ex : opp (+ 3 ∷ + 2 ∷ + 1 ∷ 0ℤ ∷ []) ≡ 0ℤ ∷ - + 1 ∷ - + 2 ∷ - + 3 ∷ []
  ex = PE.refl
