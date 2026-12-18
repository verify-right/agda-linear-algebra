{-# OPTIONS --safe --without-K #-}
-- Fifth roots of units of ℤ[φ] with 5 ∣ im, without classifying units.
--
-- Let x = a + bφ with N x = a² + ab − b² = ±1 and 5 ∣ b. Then x = r⁵ for
-- some r ∈ ℤ[φ] (`unit-root`). The proof is a descent on |b|: if b ≠ 0,
-- multiplication by φ⁵ = 3 + 5φ or ψ⁵ = −8 + 5φ (ψ = φ⁻¹ = −1 + φ) sends
-- b to 5a + 8b or 5a − 3b (`unit-reduce`), and one of the two has smaller
-- absolute value; since (5a+8b)(5a−3b) = 25·N x + b² and the two differ by
-- 11b, both being ≥ |b| would force 11 b² ≤ 4 b² (`core`). Then
-- x = (x φ⁵)·ψ⁵ and the root of x φ⁵ is multiplied by ψ. If b = 0 then
-- x = ±1 = (±1)⁵. This is the unit-handling step of the exponent-five
-- descent (FLT Short, `GoldenFive.lean`: `unit_reduce`, `unit_root`); the
-- recursion keeps the root of the *reduced* unit and multiplies by ψ, so
-- no power φ^{-s/5} has to be divided out afterwards.
module Algebra.GoldenUnitRoot where

open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_]; _+_; _*_; -_; _-_; ∣_∣)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using () renaming (solve-∀ to solveℤ)
open import Data.Product.Base using (_×_; _,_; Σ; ∃; proj₁; proj₂)
open import Function.Base using (_∘_)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Algebra.GoldenInteger using (G; _⊗_; 𝟙; φ; ring)
open import Algebra.GoldenEuclid using (N; N-mul)

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; z≤n; s≤s)
import Data.Nat.Properties as ℕP
open import Data.Nat.Induction using (<-rec)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)
import Ring.IntegerSolver ring as GS
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.CommutativeMonoid
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality as P using (_≡_; refl; sym; trans; cong; cong₂)

private
  split : ∀ x → 11 ℕ.* x ≡ 4 ℕ.* x ℕ.+ 7 ℕ.* x
  split x = ℕP.*-distribʳ-+ x 4 7

-- A ≤ B, t ≤ A, 11 t ≤ A + B, A·B ≤ 2 t² and 25 ≤ t² is impossible.
core′ : ∀ t A B → t ≤ A → A ≤ B → 11 ℕ.* t ≤ A ℕ.+ B → 25 ≤ t ℕ.* t → A ℕ.* B ≤ 2 ℕ.* (t ℕ.* t) → ⊥
core′ t A B tA AB far big prod = contradiction
  where
  2B : 11 ℕ.* t ≤ 2 ℕ.* B
  2B = ℕP.≤-trans far (ℕP.≤-trans (ℕP.+-monoˡ-≤ B AB) (ℕP.≤-reflexive (solveℕ-2B B)))
    where solveℕ-2B : ∀ y → y ℕ.+ y ≡ 2 ℕ.* y
          solveℕ-2B y = cong (y ℕ.+_) (sym (ℕP.+-identityʳ y))
  tB≤AB : t ℕ.* B ≤ A ℕ.* B
  tB≤AB = ℕP.*-monoˡ-≤ B tA
  chain : 11 ℕ.* (t ℕ.* t) ≤ 4 ℕ.* (t ℕ.* t)
  chain = begin
    11 ℕ.* (t ℕ.* t)       ≡⟨ solveℕ-a t ⟩
    t ℕ.* (11 ℕ.* t)       ≤⟨ ℕP.*-monoʳ-≤ t 2B ⟩
    t ℕ.* (2 ℕ.* B)        ≡⟨ solveℕ-b t B ⟩
    2 ℕ.* (t ℕ.* B)        ≤⟨ ℕP.*-monoʳ-≤ 2 tB≤AB ⟩
    2 ℕ.* (A ℕ.* B)        ≤⟨ ℕP.*-monoʳ-≤ 2 prod ⟩
    2 ℕ.* (2 ℕ.* (t ℕ.* t)) ≡⟨ solveℕ-c t ⟩
    4 ℕ.* (t ℕ.* t)        ∎
    where
    open ℕP.≤-Reasoning
    solveℕ-a : ∀ y → 11 ℕ.* (y ℕ.* y) ≡ y ℕ.* (11 ℕ.* y)
    solveℕ-a y = sym (trans (sym (ℕP.*-assoc y 11 y))
      (trans (cong (ℕ._* y) (ℕP.*-comm y 11)) (ℕP.*-assoc 11 y y)))
    solveℕ-b : ∀ y z → y ℕ.* (2 ℕ.* z) ≡ 2 ℕ.* (y ℕ.* z)
    solveℕ-b y z = trans (sym (ℕP.*-assoc y 2 z))
      (trans (cong (ℕ._* z) (ℕP.*-comm y 2)) (ℕP.*-assoc 2 y z))
    solveℕ-c : ∀ y → 2 ℕ.* (2 ℕ.* (y ℕ.* y)) ≡ 4 ℕ.* (y ℕ.* y)
    solveℕ-c y = sym (ℕP.*-assoc 2 2 (y ℕ.* y))
  tt : ℕ
  tt = t ℕ.* t
  cancel : 7 ℕ.* tt ≤ 0
  cancel = ℕP.+-cancelˡ-≤ (4 ℕ.* tt) (7 ℕ.* tt) 0
    (ℕP.≤-trans (ℕP.≤-reflexive (sym (split tt))) (ℕP.≤-trans chain (ℕP.≤-reflexive (sym (ℕP.+-identityʳ (4 ℕ.* tt))))))
  tt≤7tt : tt ≤ 7 ℕ.* tt
  tt≤7tt = ℕP.≤-trans (ℕP.m≤m+n tt (6 ℕ.* tt)) (ℕP.≤-reflexive (solveℕ-d tt))
    where solveℕ-d : ∀ y → y ℕ.+ 6 ℕ.* y ≡ 7 ℕ.* y
          solveℕ-d y = refl
  contradiction : ⊥
  contradiction with ℕP.≤-trans big (ℕP.≤-trans tt≤7tt cancel)
  ... | ()

-- t ≤ A and t ≤ B cannot both hold.
core : ∀ t A B → 25 ≤ t ℕ.* t → A ℕ.* B ≤ 2 ℕ.* (t ℕ.* t) → 11 ℕ.* t ≤ A ℕ.+ B → A < t ⊎ B < t
core t A B big prod far with ℕP.<-≤-connex A t | ℕP.<-≤-connex B t
... | inj₁ A<t | _ = inj₁ A<t
... | inj₂ _ | inj₁ B<t = inj₂ B<t
... | inj₂ tA | inj₂ tB with ℕP.≤-total A B
...   | inj₁ AB = ⊥-elim (core′ t A B tA AB far big prod)
...   | inj₂ BA = ⊥-elim (core′ t B A tB BA (ℕP.≤-trans far (ℕP.≤-reflexive (ℕP.+-comm A B))) big
                         (ℕP.≤-trans (ℕP.≤-reflexive (ℕP.*-comm B A)) prod))

------------------------------------------------------------------------
-- One descent step.

UnitNorm : G → Set
UnitNorm x = N x ≡ + 1 ⊎ N x ≡ -[1+ 0 ]

α β : ℤ → ℤ → ℤ
α a b = (+ 5) * a + (+ 8) * b
β a b = (+ 5) * a - (+ 3) * b

private
  prod-eq : ∀ a b → ((+ 5) * a + (+ 8) * b) * ((+ 5) * a - (+ 3) * b) ≡ (+ 25) * (a * a + a * b - b * b) + b * b
  prod-eq = solveℤ

  diff-eq : ∀ a b → ((+ 5) * a + (+ 8) * b) - ((+ 5) * a - (+ 3) * b) ≡ (+ 11) * b
  diff-eq = solveℤ

  two : ∀ y → y ℕ.+ y ≡ 2 ℕ.* y
  two y = cong (y ℕ.+_) (sym (ℕP.+-identityʳ y))

unit-reduce : ∀ a b → UnitNorm (a , b) → 5 ≤ ∣ b ∣ → ∣ α a b ∣ < ∣ b ∣ ⊎ ∣ β a b ∣ < ∣ b ∣
unit-reduce a b un 5≤t = core t A B big prod far
  where
  t = ∣ b ∣
  A = ∣ α a b ∣
  B = ∣ β a b ∣
  big : 25 ≤ t ℕ.* t
  big = ℕP.*-mono-≤ 5≤t 5≤t
  unit-abs : ∣ a * a + a * b - b * b ∣ ≡ 1
  unit-abs = cases un
    where cases : UnitNorm (a , b) → ∣ a * a + a * b - b * b ∣ ≡ 1
          cases (inj₁ e) = cong ∣_∣ e
          cases (inj₂ e) = cong ∣_∣ e
  P≤ : ∣ α a b * β a b ∣ ≤ 25 ℕ.+ t ℕ.* t
  P≤ = begin
    ∣ α a b * β a b ∣                                          ≡⟨ cong ∣_∣ (prod-eq a b) ⟩
    ∣ (+ 25) * (a * a + a * b - b * b) + b * b ∣                ≤⟨ ZP.∣i+j∣≤∣i∣+∣j∣ ((+ 25) * (a * a + a * b - b * b)) (b * b) ⟩
    ∣ (+ 25) * (a * a + a * b - b * b) ∣ ℕ.+ ∣ b * b ∣          ≡⟨ cong₂ ℕ._+_ (ZP.∣i*j∣≡∣i∣*∣j∣ (+ 25) (a * a + a * b - b * b)) (ZP.∣i*j∣≡∣i∣*∣j∣ b b) ⟩
    25 ℕ.* ∣ a * a + a * b - b * b ∣ ℕ.+ t ℕ.* t                ≡⟨ cong (λ w → 25 ℕ.* w ℕ.+ t ℕ.* t) unit-abs ⟩
    25 ℕ.+ t ℕ.* t                                              ∎
    where open ℕP.≤-Reasoning
  prod : A ℕ.* B ≤ 2 ℕ.* (t ℕ.* t)
  prod = begin
    A ℕ.* B             ≡⟨ sym (ZP.∣i*j∣≡∣i∣*∣j∣ (α a b) (β a b)) ⟩
    ∣ α a b * β a b ∣  ≤⟨ P≤ ⟩
    25 ℕ.+ t ℕ.* t      ≤⟨ ℕP.+-monoˡ-≤ (t ℕ.* t) big ⟩
    t ℕ.* t ℕ.+ t ℕ.* t ≡⟨ two (t ℕ.* t) ⟩
    2 ℕ.* (t ℕ.* t)     ∎
    where open ℕP.≤-Reasoning
  far : 11 ℕ.* t ≤ A ℕ.+ B
  far = begin
    11 ℕ.* t              ≡⟨ sym (ZP.∣i*j∣≡∣i∣*∣j∣ (+ 11) b) ⟩
    ∣ (+ 11) * b ∣        ≡⟨ cong ∣_∣ (sym (diff-eq a b)) ⟩
    ∣ α a b - β a b ∣     ≤⟨ ZP.∣i-j∣≤∣i∣+∣j∣ (α a b) (β a b) ⟩
    A ℕ.+ B               ∎
    where open ℕP.≤-Reasoning

------------------------------------------------------------------------
-- Fifth roots.

pow : ℕ → G → G
pow zero z = 𝟙
pow (suc k) z = pow k z ⊗ z

pow5 : G → G
pow5 z = pow 5 z

ψ : G
ψ = -[1+ 0 ] , + 1

-- 5 ∣ b with a witness.
Div5 : ℤ → Set
Div5 b = Σ ℤ λ k → b ≡ (+ 5) * k

private
  φ⁵ ψ⁵ : G
  φ⁵ = + 3 , + 5
  ψ⁵ = -[1+ 7 ] , + 5

  φ-pow : pow5 φ ≡ φ⁵
  φ-pow = refl
  ψ-pow : pow5 ψ ≡ ψ⁵
  ψ-pow = refl
  φψ-5 : φ⁵ ⊗ ψ⁵ ≡ 𝟙
  φψ-5 = refl
  ψφ-5 : ψ⁵ ⊗ φ⁵ ≡ 𝟙
  ψφ-5 = refl

  N-φ⁵ : N φ⁵ ≡ -[1+ 0 ]
  N-φ⁵ = refl
  N-ψ⁵ : N ψ⁵ ≡ -[1+ 0 ]
  N-ψ⁵ = refl

  -- coordinates of x·φ⁵ and x·ψ⁵
  mul-φ⁵ : ∀ a b → (a , b) ⊗ φ⁵ ≡ (+ 3 * a + + 5 * b , α a b)
  mul-φ⁵ a b = cong₂ _,_ (solveℤ-1 a b) (solveℤ-2 a b)
    where solveℤ-1 : ∀ a b → a * + 3 + b * + 5 ≡ (+ 3) * a + (+ 5) * b
          solveℤ-1 = solveℤ
          solveℤ-2 : ∀ a b → a * + 5 + b * + 3 + b * + 5 ≡ (+ 5) * a + (+ 8) * b
          solveℤ-2 = solveℤ
  mul-ψ⁵ : ∀ a b → (a , b) ⊗ ψ⁵ ≡ (-[1+ 7 ] * a + (+ 5) * b , β a b)
  mul-ψ⁵ a b = cong₂ _,_ (solveℤ-1 a b) (solveℤ-2 a b)
    where solveℤ-1 : ∀ a b → a * -[1+ 7 ] + b * + 5 ≡ (-[1+ 7 ]) * a + (+ 5) * b
          solveℤ-1 = solveℤ
          solveℤ-2 : ∀ a b → a * + 5 + b * -[1+ 7 ] + b * + 5 ≡ (+ 5) * a - (+ 3) * b
          solveℤ-2 = solveℤ

private
  open CommutativeRing ring using (*-assoc; *-identityʳ; *-comm)
  open GS using (solve; _:=_; _:*_)

  medial : ∀ p q z w → (p ⊗ q) ⊗ (z ⊗ w) ≡ (p ⊗ z) ⊗ (q ⊗ w)
  medial = solve 4 (λ p q z w → (p :* q) :* (z :* w) := (p :* z) :* (q :* w)) refl

  pow-mul : ∀ k z w → pow k (z ⊗ w) ≡ pow k z ⊗ pow k w
  pow-mul zero z w = refl
  pow-mul (suc k) z w = trans (cong (_⊗ (z ⊗ w)) (pow-mul k z w)) (medial (pow k z) (pow k w) z w)

  undo : ∀ x u v → u ⊗ v ≡ 𝟙 → (x ⊗ u) ⊗ v ≡ x
  undo x u v e = trans (*-assoc x u v) (trans (cong (x ⊗_) e) (*-identityʳ x))

  norm-flip : ∀ x u → UnitNorm x → N u ≡ -[1+ 0 ] → UnitNorm (x ⊗ u)
  norm-flip x u (inj₁ e) nu = inj₂ (trans (N-mul x u) (cong₂ _*_ e nu))
  norm-flip x u (inj₂ e) nu = inj₁ (trans (N-mul x u) (cong₂ _*_ e nu))

  div-α : ∀ a k → (+ 5) * a + (+ 8) * ((+ 5) * k) ≡ (+ 5) * (a + (+ 8) * k)
  div-α = solveℤ
  div-β : ∀ a k → (+ 5) * a - (+ 3) * ((+ 5) * k) ≡ (+ 5) * (a - (+ 3) * k)
  div-β = solveℤ

  abs-one : ∀ a → ∣ a ∣ ≡ 1 → a ≡ + 1 ⊎ a ≡ -[1+ 0 ]
  abs-one (+ 1) _ = inj₁ refl
  abs-one -[1+ 0 ] _ = inj₂ refl
  abs-one (+ 0) ()
  abs-one (+ suc (suc n)) ()
  abs-one -[1+ suc n ] ()

  scalar-norm : ∀ a → a * a + a * (+ 0) - (+ 0) * (+ 0) ≡ a * a
  scalar-norm = solveℤ

  -- norm ±1 and b = 0 force x = ±1.
  scalar-root : ∀ a → UnitNorm (a , + 0) → Σ G λ r → (a , + 0) ≡ pow5 r
  scalar-root a un with abs-one a (ℕP.m*n≡1⇒m≡1 ∣ a ∣ ∣ a ∣ (trans (sym (ZP.∣i*j∣≡∣i∣*∣j∣ a a)) (trans (cong ∣_∣ (sym (scalar-norm a))) (abs-N un))))
    where abs-N : UnitNorm (a , + 0) → ∣ N (a , + 0) ∣ ≡ 1
          abs-N (inj₁ e) = cong ∣_∣ e
          abs-N (inj₂ e) = cong ∣_∣ e
  ... | inj₁ refl = (+ 1 , + 0) , refl
  ... | inj₂ refl = (-[1+ 0 ] , + 0) , refl

Root : G → Set
Root x = Σ G λ r → x ≡ pow5 r

private
  Pn : ℕ → Set
  Pn n = ∀ x → ∣ proj₂ x ∣ ≡ n → UnitNorm x → Div5 (proj₂ x) → Root x

  big-enough : ∀ b k → b ≡ (+ 5) * k → k ≢ + 0 → 5 ≤ ∣ b ∣
  big-enough b k bk kn = ℕP.≤-trans (ℕP.*-monoʳ-≤ 5 (ℕP.n≢0⇒n>0 k≢0))
    (ℕP.≤-reflexive (sym (trans (cong ∣_∣ bk) (ZP.∣i*j∣≡∣i∣*∣j∣ (+ 5) k))))
    where k≢0 : ∣ k ∣ ≢ 0
          k≢0 z = kn (ZP.∣i∣≡0⇒i≡0 z)

  -- Multiplying by φ⁵ (resp. ψ⁵) reduces b; the root of the reduced unit
  -- is multiplied by ψ (resp. φ).
  descend-φ : ∀ n → (∀ {m} → m < n → Pn m) → ∀ a b k → ∣ b ∣ ≡ n → UnitNorm (a , b) → b ≡ (+ 5) * k →
    ∣ α a b ∣ < ∣ b ∣ → Root (a , b)
  descend-φ n ih a b k eq un bk lt = r ⊗ ψ , chain
    where
    y = (a , b) ⊗ φ⁵
    yeq = mul-φ⁵ a b
    unY : UnitNorm y
    unY = norm-flip (a , b) φ⁵ un N-φ⁵
    divY : Div5 (proj₂ y)
    divY = a + (+ 8) * k , trans (cong proj₂ yeq) (trans (cong (λ t → (+ 5) * a + (+ 8) * t) bk) (div-α a k))
    lt′ : ∣ proj₂ y ∣ < n
    lt′ = P.subst₂ _<_ (sym (cong (∣_∣ ∘ proj₂) yeq)) eq lt
    rec = ih lt′ y refl unY divY
    r = proj₁ rec
    chain : (a , b) ≡ pow5 (r ⊗ ψ)
    chain = trans (sym (undo (a , b) φ⁵ ψ⁵ φψ-5))
      (trans (cong₂ _⊗_ (proj₂ rec) (sym ψ-pow)) (sym (pow-mul 5 r ψ)))

  descend-ψ : ∀ n → (∀ {m} → m < n → Pn m) → ∀ a b k → ∣ b ∣ ≡ n → UnitNorm (a , b) → b ≡ (+ 5) * k →
    ∣ β a b ∣ < ∣ b ∣ → Root (a , b)
  descend-ψ n ih a b k eq un bk lt = r ⊗ φ , chain
    where
    y = (a , b) ⊗ ψ⁵
    yeq = mul-ψ⁵ a b
    unY : UnitNorm y
    unY = norm-flip (a , b) ψ⁵ un N-ψ⁵
    divY : Div5 (proj₂ y)
    divY = a - (+ 3) * k , trans (cong proj₂ yeq) (trans (cong (λ t → (+ 5) * a - (+ 3) * t) bk) (div-β a k))
    lt′ : ∣ proj₂ y ∣ < n
    lt′ = P.subst₂ _<_ (sym (cong (∣_∣ ∘ proj₂) yeq)) eq lt
    rec = ih lt′ y refl unY divY
    r = proj₁ rec
    chain : (a , b) ≡ pow5 (r ⊗ φ)
    chain = trans (sym (undo (a , b) ψ⁵ φ⁵ ψφ-5))
      (trans (cong₂ _⊗_ (proj₂ rec) (sym φ-pow)) (sym (pow-mul 5 r φ)))

  step : ∀ n → (∀ {m} → m < n → Pn m) → Pn n
  step n ih (a , b) eq un (k , bk) with k ZP.≟ + 0
  ... | yes kz = proj₁ sr , trans (cong (a ,_) bz) (proj₂ sr)
    where bz : b ≡ + 0
          bz = trans bk (cong ((+ 5) *_) kz)
          sr = scalar-root a (P.subst (λ y → UnitNorm (a , y)) bz un)
  ... | no kn with unit-reduce a b un (big-enough b k bk kn)
  ...   | inj₁ lt = descend-φ n ih a b k eq un bk lt
  ...   | inj₂ lt = descend-ψ n ih a b k eq un bk lt

-- Every unit x = a + bφ with 5 ∣ b is a fifth power.
unit-root : ∀ x → UnitNorm x → Div5 (proj₂ x) → Root x
unit-root x un d = <-rec Pn step ∣ proj₂ x ∣ x refl un d
