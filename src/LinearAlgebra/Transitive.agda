{-# OPTIONS --safe --without-K #-}
-- Invertible matrices act transitively on nonzero vectors.
--
-- For v, w with v_i ≠ 0 and w_j ≠ 0 there are g, h with g·h = h·g = I and g·v = w (`transitive`). Construction:
-- S_v = colrep i v⁻¹ sends v to e_i, the transposition matrix P swaps e_i and e_j, and colrep j w sends e_j to w;
-- g = colrep j w · P · S_v with inverse h = T_v · P · S_w, where T = colrep.
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.Transitive {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Fin.Properties using (_≟_)
open import Data.Fin.Permutation.Components using (transpose; transpose-inverse; transpose-transpose; transpose[i,j,j]≡i; transpose[i,j,i]≡j)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; cong)
open import Algebra.Bundles using (CommutativeRing)
open import LinearAlgebra.Elimination isField _≟_ inverse using (Matrix; Row; Field; dot; dot-cong)
open import LinearAlgebra.ImageCount isField inverse nontrivial using (_∙_; module Product)
open import LinearAlgebra.RankTranspose isField inverse nontrivial using (Id; dot-row; dot-col; dot-sym)
open import LinearAlgebra.TensorKernel isField inverse nontrivial
  using (_≈_; ≈-trans; ≈-sym; ∙-assoc; ∙-congˡ; ∙-congʳ; Id-left; Id-right)
open import LinearAlgebra.Conjugation isField inverse nontrivial using (act)
open import LinearAlgebra.ColumnReplace isField inverse nontrivial using (colrep; inv-col; colrep-inverseʳ; colrep-inverseˡ; sel)
open CommutativeRing Field using (0#; 1#)

Inv : ∀ {n} → Matrix n n → Matrix n n → Set
Inv {n} g h = (g ∙ h ≈ Id n) × (h ∙ g ≈ Id n)

inv-mul : ∀ {n} {a a′ b b′ : Matrix n n} → Inv a a′ → Inv b b′ → Inv (a ∙ b) (b′ ∙ a′)
inv-mul {a = a} {a′} {b} {b′} (aa , a′a) (bb , b′b) = side a a′ b b′ aa bb , side b′ b a′ a b′b a′a
  where
  -- (a·b)·(b′·a′) = I from a·a′ = I and b·b′ = I.
  side : ∀ (a a′ b b′ : Matrix _ _) → a ∙ a′ ≈ Id _ → b ∙ b′ ≈ Id _ → (a ∙ b) ∙ (b′ ∙ a′) ≈ Id _
  side a a′ b b′ aa bb = ≈-trans (∙-assoc a b (b′ ∙ a′))
    (≈-trans (∙-congʳ a (≈-trans (≈-sym (∙-assoc b b′ a′)) (≈-trans (∙-congˡ a′ bb) (Id-left a′)))) aa)

act-∙ : ∀ {n} (A B : Matrix n n) v a → act (A ∙ B) v a ≡ act A (act B v) a
act-∙ A B v a = Product.assoc A B a v

act-Id : ∀ {n} (v : Row n) a → act (Id n) v a ≡ v a
act-Id v a = dot-row a v

private
  dot-congˡ : ∀ {n} (r s x : Row n) → (∀ i → r i ≡ s i) → dot r x ≡ dot s x
  dot-congˡ r s x e = trans (dot-sym r x) (trans (dot-cong x e) (dot-sym x s))

act-≈ : ∀ {n} {A B : Matrix n n} → A ≈ B → ∀ v a → act A v a ≡ act B v a
act-≈ {A = A} {B} e v a = dot-congˡ (A a) (B a) v (e a)

-- The i-th unit vector.
e : ∀ {n} → Fin n → Row n
e i j = Id _ j i

colrep-pivot : ∀ {n} (i : Fin n) (x : Row n) a → colrep i x a i ≡ x a
colrep-pivot i x a with i ≟ i
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

act-colrep-e : ∀ {n} (i : Fin n) (x : Row n) a → act (colrep i x) (e i) a ≡ x a
act-colrep-e i x a = trans (dot-col (colrep i x a) i) (colrep-pivot i x a)

-- Permutation matrices.
Pm : ∀ {n} → (Fin n → Fin n) → Matrix n n
Pm f a c = Id _ (f a) c

Pm-act : ∀ {n} (f : Fin n → Fin n) (y : Row n) a → act (Pm f) y a ≡ y (f a)
Pm-act f y a = dot-row (f a) y

Pm-mul : ∀ {n} (f g : Fin n → Fin n) → (∀ a → g (f a) ≡ a) → Pm f ∙ Pm g ≈ Id n
Pm-mul f g gf a b = trans (dot-row (f a) (λ c → Id _ (g c) b)) (cong (λ z → Id _ z b) (gf a))

swap-inv : ∀ {n} (i j : Fin n) → Inv (Pm (transpose i j)) (Pm (transpose j i))
swap-inv i j = Pm-mul (transpose i j) (transpose j i) (λ a → transpose-inverse j i) , Pm-mul (transpose j i) (transpose i j) (λ a → transpose-inverse i j)

Id-diag : ∀ {n} (k : Fin n) → Id n k k ≡ 1#
Id-diag k with k ≟ k
... | yes _ = refl
... | no ne = ⊥-elim (ne refl)

Id-off : ∀ {n} {i j : Fin n} → i ≢ j → Id n i j ≡ 0#
Id-off {i = i} {j} ne with i ≟ j
... | yes e = ⊥-elim (ne e)
... | no _ = refl

swap-e′ : ∀ {n} (i j : Fin n) a → Id n (transpose i j a) i ≡ Id n a j
swap-e′ i j a with a ≟ j
... | yes eq = trans (cong (λ z → Id _ z i) (trans (cong (transpose i j) eq) (transpose[i,j,j]≡i i j))) (Id-diag i)
... | no ne = Id-off (λ eq → ne (trans (sym (transpose-transpose eq)) (transpose[i,j,j]≡i j i)))

swap-e : ∀ {n} (i j : Fin n) a → act (Pm (transpose i j)) (e i) a ≡ e j a
swap-e i j a = trans (Pm-act (transpose i j) (e i) a) (swap-e′ i j a)

act-ext : ∀ {n} (A : Matrix n n) {y z : Row n} → (∀ b → y b ≡ z b) → ∀ a → act A y a ≡ act A z a
act-ext A e a = dot-cong (A a) e

-- Invertible matrices act transitively on nonzero vectors.
transitive : ∀ {n} (i j : Fin n) (v w : Row n) → v i ≢ 0# → w j ≢ 0# →
  ∃ λ g → ∃ λ h → Inv g h × (∀ a → act g v a ≡ w a)
transitive {n} i j v w vi wj = g , h , invgh , action
  where
  ιv = proj₁ (inverse (v i) vi)
  ιw = proj₁ (inverse (w j) wj)
  xv = proj₂ (inverse (v i) vi)
  xw = proj₂ (inverse (w j) wj)
  Tv = colrep i v
  Sv = colrep i (inv-col i v ιv xv)
  Tw = colrep j w
  Sw = colrep j (inv-col j w ιw xw)
  P = Pm (transpose i j)
  P′ = Pm (transpose j i)
  invv : Inv Tv Sv
  invv = colrep-inverseʳ i v ιv xv , colrep-inverseˡ i v ιv xv
  invw : Inv Tw Sw
  invw = colrep-inverseʳ j w ιw xw , colrep-inverseˡ j w ιw xw
  g = Tw ∙ (P ∙ Sv)
  h = (Tv ∙ P′) ∙ Sw
  invgh : Inv g h
  invgh = inv-mul invw (inv-mul (swap-inv i j) (proj₂ invv , proj₁ invv))

  step1 : ∀ b → act Sv v b ≡ e i b
  step1 b = trans (act-ext Sv (λ c → sym (act-colrep-e i v c)) b)
    (trans (sym (act-∙ Sv Tv (e i) b)) (trans (act-≈ (proj₂ invv) (e i) b) (act-Id (e i) b)))

  step2 : ∀ a → act (P ∙ Sv) v a ≡ e j a
  step2 a = trans (act-∙ P Sv v a) (trans (act-ext P step1 a) (swap-e i j a))

  action : ∀ a → act g v a ≡ w a
  action a = trans (act-∙ Tw (P ∙ Sv) v a) (trans (act-ext Tw step2 a) (act-colrep-e j w a))
