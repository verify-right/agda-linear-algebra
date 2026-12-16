{-# OPTIONS --safe --without-K #-}
-- Strict monotonicity of counting over Row n.
-- If P ⊆ Q (both invariant under pointwise-equal rows) and some x satisfies Q but not P,
-- then #P < #Q.  Used to turn "rank [A;B] = rank B" into "rows of A are combinations of rows of B".
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module LinearAlgebra.RankStrict {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → x ⊗ y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Data.Nat.Base as ℕ using (zero; suc; _≤_; _<_; _+_; z≤n; s≤s)

open import Data.Nat.Properties using (+-mono-≤; +-mono-<-≤; +-mono-≤-<; ≤-refl; ≤-trans; +-0-commutativeMonoid)
open import Data.Fin.Base as Fin using ()
open import Data.Fin.Properties using (_≟_)
open import Data.Bool.Base using (if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Vec.Functional using () renaming (_∷_ to cons)
open import Relation.Nullary using (Dec; yes; no; does)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; subst)
open import Algebra.Properties.CommutativeMonoid.Sum +-0-commutativeMonoid using (sum)
open import LinearAlgebra.Elimination isField _≟_ inverse
open import LinearAlgebra.KernelCount isField inverse using (Σrow; #)

private
  sum-strict : ∀ k {f g : Fin.Fin k → ℕ} (a : Fin.Fin k) → (∀ i → f i ≤ g i) → f a < g a → sum {k} f < sum {k} g
  sum-strict (suc k) Fin.zero le lt = +-mono-<-≤ lt (sum-le k (λ i → le (Fin.suc i)))
    where sum-le : ∀ k {f g : Fin.Fin k → ℕ} → (∀ i → f i ≤ g i) → sum {k} f ≤ sum {k} g
          sum-le zero le = z≤n
          sum-le (suc k) le = +-mono-≤ (le Fin.zero) (sum-le k (λ i → le (Fin.suc i)))
  sum-strict (suc k) (Fin.suc a) le lt = +-mono-≤-< (le Fin.zero) (sum-strict k a (λ i → le (Fin.suc i)) lt)

  tail-eq : ∀ {n} (x : Row (suc n)) → x ≐ cons (x Fin.zero) (λ i → x (Fin.suc i))
  tail-eq x Fin.zero = refl
  tail-eq x (Fin.suc i) = refl

  Σrow-strict : ∀ {n} {f g : Row n → ℕ} → (∀ x y → x ≐ y → f x ≡ f y) → (∀ x y → x ≐ y → g x ≡ g y) →
    (∀ x → f x ≤ g x) → ∀ x₀ → f x₀ < g x₀ → Σrow f < Σrow g
  Σrow-strict {zero} {f} {g} fi gi le x₀ lt = subst₂ʳ (fi x₀ (λ ()) (λ ())) (gi x₀ (λ ()) (λ ())) lt
    where subst₂ʳ : ∀ {a b c d : ℕ} → a ≡ b → c ≡ d → a < c → b < d
          subst₂ʳ refl refl l = l
  Σrow-strict {suc n} {f} {g} fi gi le x₀ lt = sum-strict q (x₀ Fin.zero)
    (λ a → inner-le a) (Σrow-strict {n} (λ x y e → fi _ _ (ext e)) (λ x y e → gi _ _ (ext e)) (λ y → le _) (λ i → x₀ (Fin.suc i))
      (sub (fi _ _ (tail-eq x₀)) (gi _ _ (tail-eq x₀)) lt))
    where
    ext : ∀ {a y y′} → y ≐ y′ → cons {n = n} a y ≐ cons a y′
    ext e Fin.zero = refl
    ext e (Fin.suc i) = e i
    sub : ∀ {a b c d : ℕ} → a ≡ b → c ≡ d → a < c → b < d
    sub refl refl l = l
    inner-le : ∀ a → Σrow (λ y → f (cons a y)) ≤ Σrow (λ y → g (cons a y))
    inner-le a = Σrow-le (λ y → le (cons a y))
      where Σrow-le : ∀ {m} {f g : Row m → ℕ} → (∀ x → f x ≤ g x) → Σrow f ≤ Σrow g
            Σrow-le {zero} le = le _
            Σrow-le {suc m} le = sum-le′ q (λ a → Σrow-le (λ y → le (cons a y)))
              where sum-le′ : ∀ k {f g : Fin.Fin k → ℕ} → (∀ i → f i ≤ g i) → sum {k} f ≤ sum {k} g
                    sum-le′ zero le = z≤n
                    sum-le′ (suc k) le = +-mono-≤ (le Fin.zero) (sum-le′ k (λ i → le (Fin.suc i)))

#-strict : ∀ {n} {P Q : Row n → Set} (P? : ∀ x → Dec (P x)) (Q? : ∀ x → Dec (Q x)) →
  (∀ x y → x ≐ y → P x → P y) → (∀ x y → x ≐ y → Q x → Q y) → (∀ x → P x → Q x) →
  ∀ x₀ → Q x₀ → (P x₀ → ⊥) → # P? < # Q?
#-strict {P = P} {Q} P? Q? Pi Qi inc x₀ q0 np = Σrow-strict (ind P? Pi) (ind Q? Qi) one x₀ strict
  where
  ind : ∀ {R : Row _ → Set} (R? : ∀ x → Dec (R x)) → (∀ x y → x ≐ y → R x → R y) →
    ∀ x y → x ≐ y → (if does (R? x) then 1 else 0) ≡ (if does (R? y) then 1 else 0)
  ind R? Ri x y e with R? x | R? y
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes a | no b = ⊥-elim (b (Ri x y e a))
  ... | no a | yes b = ⊥-elim (a (Ri y x (λ i → sym (e i)) b))
  one : ∀ x → (if does (P? x) then 1 else 0) ≤ (if does (Q? x) then 1 else 0)
  one x with P? x | Q? x
  ... | yes p | yes _ = s≤s z≤n
  ... | yes p | no ¬q = ⊥-elim (¬q (inc x p))
  ... | no _ | yes _ = z≤n
  ... | no _ | no _ = z≤n
  strict : (if does (P? x₀) then 1 else 0) < (if does (Q? x₀) then 1 else 0)
  strict with P? x₀ | Q? x₀
  ... | no _ | yes _ = s≤s z≤n
  ... | yes p | _ = ⊥-elim (np p)
  ... | no _ | no ¬q = ⊥-elim (¬q q0)

open import Data.Nat.Base using (_^_; NonZero)
open import Data.Nat.Properties using (^-monoʳ-≤; m^n≢0; m<m*n; *-comm; <-irrefl; <-≤-trans; ≰⇒>; _≤?_)
open import Data.Nat.Base using (_≰_)
open import LinearAlgebra.KernelCount isField inverse using (kernel?; kernel-count)

private
  cast : ∀ {a b c d : ℕ} → a ≡ b → c ≡ d → a ℕ.< c → b ℕ.< d
  cast refl refl x = x

  ki : ∀ {r n} (H : Matrix r n) x y → x ≐ y → Kernel H x → Kernel H y
  ki H x y e kx i = trans (sym (dot-cong (H i) e)) (kx i)

  two≤q : 2 ≤ q
  two≤q = go2 𝟙 𝟘 nontrivial
    where go2 : ∀ {k} (a b : Fin k) → a ≢ b → 2 ≤ k
          go2 {suc zero} Fin.zero Fin.zero ne = ⊥-elim (ne refl)
          go2 {suc (suc _)} _ _ _ = s≤s (s≤s z≤n)

  power-strict : ∀ a b → q ^ a ℕ.< q ^ b → a ℕ.< b
  power-strict a b lt with b ≤? a
  ... | no ¬ = ≰⇒> ¬
  ... | yes b≤a = ⊥-elim (<-irrefl refl (<-≤-trans lt (^-monoʳ-≤ q {{nz}} b≤a)))
    where nz : NonZero q
          nz = ℕ.>-nonZero (≤-trans (s≤s z≤n) two≤q)

-- ker G ⊆ ker S and some v ∈ ker S ∖ ker G  ⇒  nullity G < nullity S.
nullity-strict : ∀ {r p n} (S : Matrix r n) (G : Matrix p n) → (∀ v → Kernel G v → Kernel S v) →
  ∀ v → Kernel S v → (Kernel G v → ⊥) → Solve.nullity G ℕ.< Solve.nullity S
nullity-strict S G inc v kv ng = power-strict _ _
  (cast (kernel-count G) (kernel-count S) (#-strict (kernel? G) (kernel? S) (ki G) (ki S) inc v kv ng))

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (_,_; _×_)
open import LinearAlgebra.Factorization isField _≟_ inverse using (Factors; factor?; Separates)

-- Dichotomy: the rows of G are combinations of the rows of S, or intersecting
-- with ker G strictly lowers the nullity (H any matrix with ker H = ker S ∩ ker G).
factors-or-drop : ∀ {r p t n} (S : Matrix r n) (G : Matrix p n) (H : Matrix t n) →
  (∀ v → Kernel H v → Kernel S v × Kernel G v) → (∀ v → Kernel S v → Kernel G v → Kernel H v) →
  Factors G S ⊎ Solve.nullity H ℕ.< Solve.nullity S
factors-or-drop S G H out inn with factor? S G
... | inj₁ F = inj₁ F
... | inj₂ (i , v , kv , nz) = inj₂ (nullity-strict S H (λ w kw → proj₁ (out w kw)) v kv
  (λ kh → nz (proj₂ (out v kh) i)))
  where open import Data.Product.Base using (proj₁; proj₂)
