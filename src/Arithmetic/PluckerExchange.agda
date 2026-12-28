{-# OPTIONS --safe --without-K #-}
-- The Grassmann–Plücker exchange identity over a commutative ring.
--
-- Let s₁ … s_{m−1} and t₀ … t_m be rows in Rᵐ and write
--   φ(t) = det(t, s₁, …, s_{m−1})            (`φ`, linear in t).
-- Then
--   Σ_{k=0..m} (−1)ᵏ · φ(t_k) · det(t₀ … t̂_k … t_m) = 0     (`plucker`).
-- Corollary (`exchange`): for a basis B₁ = (a, s) and B₂ = (b₀ … b_{m−1}),
--   det B₁ · det B₂ = Σ_j (−1)^j det(b_j, s) · det(a, b₀ … b̂_j … b_{m−1}),
-- i.e. det B₁·det B₂ is a signed sum of the products of the two bases
-- obtained by exchanging a with b_j. Terms with b_j among the rows s vanish.
--
-- Proof. Put Q F (t₀ … t_n) = Σ_k (−1)ᵏ φ(t_k) F(t̂_k). For F alternating and
-- multilinear in n rows, Q F is alternating and multilinear in n+1 rows
-- (`alternating-Q`, `multilinear-Q`). An alternating multilinear form in more
-- than m rows of Rᵐ vanishes (`alt-ml-vanish`: expand on unit rows; a word of
-- more than m letters repeats a letter after sorting). Apply this to
-- F = det on m rows. Only the multilinear expansion and the sign machinery of
-- `Matrix.Determinant.Sign` are used; no division, no cofactor expansion.
-- References: W. Fulton, Young Tableaux, Cambridge UP, 1997, §8.1
--   (Plücker relations); K. Murota, Discrete Convex Analysis, SIAM, 2003,
--   Section 5.2.2 (exchange axiom for determinants). Constructive
--   counterpart over an arbitrary commutative ring (no field, no choice).
-- `Arithmetic.AngularOrder.plucker` is the case m = 2 of three vectors in
-- the plane; it is not reused.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.PluckerExchange {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
import Level
open import Data.Nat.Base as ℕ using (ℕ; zero; suc)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Vec.Base using (Vec; []; _∷_; map; lookup)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
import Relation.Binary.PropositionalEquality as P
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Alternating R using (Alternating; Adjacent; adjacent-zero; alt-map; alt-cong; alt-+; alt-scale)
open import Matrix.Base semiring using (I)
open import Matrix.Ring ring using (sum-neg)
open import Matrix.Determinant R using (Row; D; box; box-cong; box-const-zero; term)
open import Matrix.Determinant R using (D-alternating)
open import Matrix.Determinant.Sign R using (sort; sort-alternating; sort-classify; increasing-bound; Increasing)
open import Matrix.Determinant.Multilinear R using (Multilinear; expansion; D-multilinear; ml-cong; ml-scale; ml-+)
open import Matrix.Adjugate R using (row-linear; unit)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)

private
  variable m : ℕ

------------------------------------------------------------------------
-- Small ring facts

private
  neg-zero : - 0# ≈ 0#
  neg-zero = trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#)

  sum-neg-scale : ∀ {n} (c x : Fin n → Carrier) → - sum {n} (λ k → c k * x k) ≈ sum {n} (λ k → (- c k) * x k)
  sum-neg-scale c x = trans (sym (sum-neg (λ k → c k * x k))) (sum-cong-≋ (λ k → solve 2 (λ s y → :- (s :* y) := (:- s) :* y) refl (c k) (x k)))

  sum-zero : ∀ n → sum {n} (λ _ → 0#) ≈ 0#
  sum-zero zero = refl
  sum-zero (suc n) = trans (+-identityˡ _) (sum-zero n)

------------------------------------------------------------------------
-- Negation

private
  ml-neg : ∀ {d} {Φ : Vec (Row m) d → Carrier} → Multilinear Φ → Multilinear (λ rs → - Φ rs)
  ml-neg ml = ml-cong (λ rs → solve 1 (λ x → (:- con (+ 1)) :* x := :- x) refl _) (ml-scale (- 1#) ml)

  alt-neg : ∀ {a} {X : Set a} {d} {G : Vec X d → Carrier} → Alternating G → Alternating (λ v → - G v)
  alt-neg alt = alt-cong (λ v → solve 1 (λ x → (:- con (+ 1)) :* x := :- x) refl _) (alt-scale (- 1#) alt)

------------------------------------------------------------------------
-- Alternating multilinear forms in more than m rows of Rᵐ vanish.

alt-ml-vanish : ∀ {d} {Φ : Vec (Row m) d → Carrier} → Alternating Φ → Multilinear Φ → m ℕ.< d → ∀ rs → Φ rs ≈ 0#
alt-ml-vanish {m = m} {d = d} {Φ} alt ml m<d rs = trans (expansion ml rs) (trans (box-cong {d = d} unit-zero) (box-const-zero {d = d}))
  where
  altI = alt-map I alt
  unit-zero : ∀ σ → term rs σ * Φ (map I σ) ≈ 0#
  unit-zero σ = trans (*-congˡ (value σ (sort-classify σ))) (zeroʳ _)
    where
    value : ∀ σ → Increasing 0 (sort σ) ⊎ Adjacent (sort σ) → Φ (map I σ) ≈ 0#
    value σ (inj₁ inc) = ⊥-elim (NP.<⇒≱ m<d (increasing-bound (sort σ) inc))
    value σ (inj₂ adj) = trans (sort-alternating altI σ) (trans (*-congˡ (adjacent-zero altI adj)) (zeroʳ _))

------------------------------------------------------------------------
-- The signed form Q

module _ {m : ℕ} (φ : Row m → Carrier) (φ-lin : ∀ r → φ r ≈ sum {m} (λ a → r a * φ (I a))) where

  -- Q n F (t₀ … t_n) = Σ_k (−1)ᵏ φ(t_k) F(t₀ … t̂_k … t_n), by recursion on n.
  Q : ∀ n → (Vec (Row m) n → Carrier) → Vec (Row m) (suc n) → Carrier
  Q zero F (u ∷ []) = φ u * F []
  Q (suc n) F (u ∷ us) = φ u * F us + - Q n (λ w → F (u ∷ w)) us

  Q-cong : ∀ n {F G : Vec (Row m) n → Carrier} → (∀ w → F w ≈ G w) → ∀ ts → Q n F ts ≈ Q n G ts
  Q-cong zero e (u ∷ []) = *-congˡ (e [])
  Q-cong (suc n) e (u ∷ us) = +-cong (*-congˡ (e us)) (-‿cong (Q-cong n (λ w → e (u ∷ w)) us))

  Q-zero : ∀ n {F : Vec (Row m) n → Carrier} → (∀ w → F w ≈ 0#) → ∀ ts → Q n F ts ≈ 0#
  Q-zero zero e (u ∷ []) = trans (*-congˡ (e [])) (zeroʳ _)
  Q-zero (suc n) e (u ∷ us) = trans (+-cong (trans (*-congˡ (e us)) (zeroʳ _)) (-‿cong (Q-zero n (λ w → e (u ∷ w)) us)))
    (trans (+-congˡ neg-zero) (+-identityˡ 0#))

  Q-neg : ∀ n (F : Vec (Row m) n → Carrier) ts → Q n (λ w → - F w) ts ≈ - Q n F ts
  Q-neg zero F (u ∷ []) = solve 2 (λ x y → x :* (:- y) := :- (x :* y)) refl _ _
  Q-neg (suc n) F (u ∷ us) = trans (+-cong refl (-‿cong (Q-neg n (λ w → F (u ∷ w)) us)))
    (solve 3 (λ x y z → x :* (:- y) :+ :- (:- z) := :- (x :* y :+ :- z)) refl (φ u) (F us) (Q n (λ w → F (u ∷ w)) us))

  -- Q is linear over Σ_a r_a G_a.
  Q-sum : ∀ n (r : Row m) (G : Fin m → Vec (Row m) n → Carrier) ts →
    Q n (λ w → sum {m} (λ a → r a * G a w)) ts ≈ sum {m} (λ a → r a * Q n (G a) ts)
  Q-sum zero r G (u ∷ []) = trans (*-distribˡ-sum {m} (φ u) _)
    (sum-cong-≋ {m} (λ a → solve 3 (λ x p q → x :* (p :* q) := p :* (x :* q)) refl (φ u) (r a) (G a [])))
  Q-sum (suc n) r G (u ∷ us) = begin
    φ u * sum {m} (λ a → r a * G a us) + - Q n (λ w → sum {m} (λ a → r a * G a (u ∷ w))) us
      ≈⟨ +-cong (*-distribˡ-sum {m} (φ u) _) (-‿cong (Q-sum n r (λ a w → G a (u ∷ w)) us)) ⟩
    sum {m} (λ a → φ u * (r a * G a us)) + - sum {m} (λ a → r a * Q n (λ w → G a (u ∷ w)) us)
      ≈⟨ +-cong (sum-cong-≋ {m} (λ a → solve 3 (λ x p q → x :* (p :* q) := p :* (x :* q)) refl (φ u) (r a) (G a us)))
                (sym (sum-neg {m} (λ a → r a * Q n (λ w → G a (u ∷ w)) us))) ⟩
    sum {m} (λ a → r a * (φ u * G a us)) + sum {m} (λ a → - (r a * Q n (λ w → G a (u ∷ w)) us))
      ≈⟨ sym (∑-distrib-+ {m} _ _) ⟩
    sum {m} (λ a → r a * (φ u * G a us) + - (r a * Q n (λ w → G a (u ∷ w)) us))
      ≈⟨ sum-cong-≋ {m} (λ a → solve 3 (λ x y z → x :* y :+ :- (x :* z) := x :* (y :+ :- z)) refl (r a) (φ u * G a us) (Q n (λ w → G a (u ∷ w)) us)) ⟩
    sum {m} (λ a → r a * (φ u * G a us + - Q n (λ w → G a (u ∷ w)) us)) ∎

  ----------------------------------------------------------------------
  -- Q preserves multilinearity

  multilinear-Q : ∀ n {F : Vec (Row m) n → Carrier} → Multilinear F → Multilinear (Q n F)
  multilinear-Q zero {F} _ = (λ { r [] → trans (*-congʳ (φ-lin r)) (trans (*-distribʳ-sum {m} (F []) _) (sum-cong-≋ {m} (λ a → *-assoc (r a) (φ (I a)) (F [])))) }) , λ _ → tt
  multilinear-Q (suc n) {F} mlF@(headF , tailF) = head , λ r → ml-+ {Φ = λ rs → φ r * F rs} {Ψ = λ rs → - Q n (λ w → F (r ∷ w)) rs} (ml-scale {k = m} {d = suc n} (φ r) {F} mlF) (ml-neg {Φ = Q n (λ w → F (r ∷ w))} (multilinear-Q n (tailF r)))
    where
    head : ∀ r rs → Q (suc n) F (r ∷ rs) ≈ sum {m} (λ a → r a * Q (suc n) F (I a ∷ rs))
    head r rs = begin
      φ r * F rs + - Q n (λ w → F (r ∷ w)) rs
        ≈⟨ +-cong (trans (*-congʳ (φ-lin r)) (trans (*-distribʳ-sum {m} (F rs) _) (sum-cong-≋ {m} (λ a → *-assoc (r a) (φ (I a)) (F rs)))))
                  (-‿cong (trans (Q-cong n (λ w → headF r w) rs) (Q-sum n r (λ a w → F (I a ∷ w)) rs))) ⟩
      sum {m} (λ a → r a * (φ (I a) * F rs)) + - sum {m} (λ a → r a * Q n (λ w → F (I a ∷ w)) rs)
        ≈⟨ +-congˡ (sym (sum-neg {m} _)) ⟩
      sum {m} (λ a → r a * (φ (I a) * F rs)) + sum {m} (λ a → - (r a * Q n (λ w → F (I a ∷ w)) rs))
        ≈⟨ sym (∑-distrib-+ {m} _ _) ⟩
      sum {m} (λ a → r a * (φ (I a) * F rs) + - (r a * Q n (λ w → F (I a ∷ w)) rs))
        ≈⟨ sum-cong-≋ {m} (λ a → solve 3 (λ x y z → x :* y :+ :- (x :* z) := x :* (y :+ :- z)) refl (r a) (φ (I a) * F rs) (Q n (λ w → F (I a ∷ w)) rs)) ⟩
      sum {m} (λ a → r a * Q (suc n) F (I a ∷ rs)) ∎

  ----------------------------------------------------------------------
  -- Q preserves alternation

  alternating-Q : ∀ n {F : Vec (Row m) n → Carrier} → Alternating F → Alternating (Q n F)
  alternating-Q zero _ = tt , λ _ → tt
  alternating-Q (suc zero) {F} altF = head , λ x → tt , λ _ → tt
    where
    head : _
    head = (λ x y v → head-swap x y v) , λ x v → head-same x v
      where
      head-swap : ∀ x y (v : Vec (Row m) 0) → Q 1 F (x ∷ y ∷ v) ≈ - Q 1 F (y ∷ x ∷ v)
      head-swap x y [] = solve 2 (λ a b → a :+ :- b := :- (b :+ :- a)) refl (φ x * F (y ∷ [])) (φ y * F (x ∷ []))
      head-same : ∀ x (v : Vec (Row m) 0) → Q 1 F (x ∷ x ∷ v) ≈ 0#
      head-same x [] = solve 1 (λ a → a :+ :- a := con (+ 0)) refl _
  alternating-Q (suc (suc n)) {F} altF@((swapF , sameF) , tailF) = head , λ x →
    alt-cong {G = λ v → φ x * F v + - Q (suc n) (λ w → F (x ∷ w)) v} (λ v → refl′ x v)
      (alt-+ {G = λ v → φ x * F v} {H = λ v → - Q (suc n) (λ w → F (x ∷ w)) v} (alt-scale {d = suc (suc n)} (φ x) {F} altF) (alt-neg {G = Q (suc n) (λ w → F (x ∷ w))} (alternating-Q (suc n) (tailF x))))
    where
    refl′ : ∀ x v → φ x * F v + - Q (suc n) (λ w → F (x ∷ w)) v ≈ Q (suc (suc n)) F (x ∷ v)
    refl′ x v = refl
    head : _
    head = (λ x y v → head-swap x y v) , λ x v → head-same x v
      where
      head-swap : ∀ x y (v : Vec (Row m) (suc n)) → Q (suc (suc n)) F (x ∷ y ∷ v) ≈ - Q (suc (suc n)) F (y ∷ x ∷ v)
      head-swap x y v = begin
        φ x * F (y ∷ v) + - (φ y * F (x ∷ v) + - Q n (λ w → F (x ∷ y ∷ w)) v)
          ≈⟨ +-cong refl (-‿cong (+-congˡ (-‿cong (trans (Q-cong n (λ w → swapF x y w) v) (Q-neg n (λ w → F (y ∷ x ∷ w)) v))))) ⟩
        φ x * F (y ∷ v) + - (φ y * F (x ∷ v) + - - Q n (λ w → F (y ∷ x ∷ w)) v)
          ≈⟨ solve 3 (λ a b q → a :+ :- (b :+ :- (:- q)) := :- (b :+ :- (a :+ :- q))) refl _ _ _ ⟩
        - (φ y * F (x ∷ v) + - (φ x * F (y ∷ v) + - Q n (λ w → F (y ∷ x ∷ w)) v)) ∎
      head-same : ∀ x (v : Vec (Row m) (suc n)) → Q (suc (suc n)) F (x ∷ x ∷ v) ≈ 0#
      head-same x v = begin
        φ x * F (x ∷ v) + - (φ x * F (x ∷ v) + - Q n (λ w → F (x ∷ x ∷ w)) v)
          ≈⟨ +-cong refl (-‿cong (+-congˡ (-‿cong (Q-zero n (λ w → sameF x w) v)))) ⟩
        φ x * F (x ∷ v) + - (φ x * F (x ∷ v) + - 0#)
          ≈⟨ solve 1 (λ a → a :+ :- (a :+ :- con (+ 0)) := con (+ 0)) refl _ ⟩
        0# ∎

  -- The vanishing theorem for Q: apply it to F = D on m rows.
  Q-D : ∀ ts → Q m D ts ≈ 0#
  Q-D ts = alt-ml-vanish (alternating-Q m (D-alternating m)) (multilinear-Q m D-multilinear) (NP.n<1+n m) ts

------------------------------------------------------------------------
-- The explicit signed sum

sgn : ℕ → Carrier
sgn zero = 1#
sgn (suc k) = - sgn k

-- Delete the k-th entry.
del : ∀ {a} {A : Set a} {n} → Vec A (suc n) → Fin (suc n) → Vec A n
del (u ∷ us) Fin.zero = us
del {n = suc n} (u ∷ us) (Fin.suc k) = u ∷ del us k

module _ {m : ℕ} (φ : Row m → Carrier) (φ-lin : ∀ r → φ r ≈ sum {m} (λ a → r a * φ (I a))) where

  Q≈sum : ∀ n (F : Vec (Row m) n → Carrier) ts →
    Q φ φ-lin n F ts ≈ sum {suc n} (λ k → sgn (toℕ k) * (φ (lookup ts k) * F (del ts k)))
  Q≈sum zero F (u ∷ []) = solve 1 (λ x → x := con (+ 1) :* x :+ con (+ 0)) refl _
  Q≈sum (suc n) F (u ∷ us) = begin
    φ u * F us + - Q φ φ-lin n (λ w → F (u ∷ w)) us
      ≈⟨ +-cong (sym (*-identityˡ _)) (-‿cong (Q≈sum n (λ w → F (u ∷ w)) us)) ⟩
    1# * (φ u * F us) + - sum {suc n} (λ k → sgn (toℕ k) * (φ (lookup us k) * F (u ∷ del us k)))
      ≈⟨ +-congˡ (sum-neg-scale (λ k → sgn (toℕ k)) (λ k → φ (lookup us k) * F (u ∷ del us k))) ⟩
    1# * (φ u * F us) + sum {suc n} (λ k → - sgn (toℕ k) * (φ (lookup us k) * F (u ∷ del us k))) ∎

------------------------------------------------------------------------
-- The Grassmann–Plücker identity

module _ {n : ℕ} (s : Vec (Row (suc n)) n) where

  -- φ(t) = det(t, s₁ … s_{m−1}), m = n + 1
  φs : Row (suc n) → Carrier
  φs t = D (t ∷ s)

  φs-lin : ∀ r → φs r ≈ sum {suc n} (λ a → r a * φs (I a))
  φs-lin r = row-linear (r ∷ s) Fin.zero r

  plucker : ∀ (ts : Vec (Row (suc n)) (suc (suc n))) →
    sum {suc (suc n)} (λ k → sgn (toℕ k) * (D (lookup ts k ∷ s) * D (del ts k))) ≈ 0#
  plucker ts = trans (sym (Q≈sum φs φs-lin (suc n) D ts)) (Q-D φs φs-lin ts)

  -- Exchange identity: B₁ = (a, s), B₂ = rows b₀ … b_{m−1}.
  exchange : ∀ (a : Row (suc n)) (B : Vec (Row (suc n)) (suc n)) →
    D (a ∷ s) * D B ≈ sum {suc n} (λ j → sgn (toℕ j) * (D (lookup B j ∷ s) * D (a ∷ del B j)))
  exchange a B = begin
    D (a ∷ s) * D B
      ≈⟨ solve 2 (λ x t → x := (x :+ :- t) :+ t) refl _ T ⟩
    (D (a ∷ s) * D B + - T) + T
      ≈⟨ +-congʳ (trans (sym (+-cong (*-identityˡ _) neg-sum)) (plucker (a ∷ B))) ⟩
    0# + T
      ≈⟨ +-identityˡ T ⟩
    T ∎
    where
    T = sum {suc n} (λ j → sgn (toℕ j) * (D (lookup B j ∷ s) * D (a ∷ del B j)))
    neg-sum : sum {suc n} (λ j → - sgn (toℕ j) * (D (lookup B j ∷ s) * D (a ∷ del B j))) ≈ - T
    neg-sum = sym (sum-neg-scale (λ j → sgn (toℕ j)) (λ j → D (lookup B j ∷ s) * D (a ∷ del B j)))
