{-# OPTIONS --safe --without-K #-}
-- Quadratic algebras R[θ]/(θ² − Aθ − B) as finite free algebras.
--
-- Basis (1, θ), with θ² = A·θ + B. For z = u + vθ (`quad u v`):
--   conjugate  z̄ = (u + A v) − vθ,       trace Tr z = 2u + A v,
--   norm       N z = u² + A u v − B v²,
-- computed from the regular representation M z (`Algebra.FiniteFree`).
-- `table` is the structure-constant table; its associativity, unit and
-- commutativity laws are checked case by case on the four basis products.
-- Results: `trace-quad`, `norm-quad`, `quad-mul`, `conj-product₀/₁` (z·z̄ = N z),
--   `conj-conj`, `norm-conj`, `disc-quad` (disc = A² + 4B).
-- Reference: D. A. Marcus, Number Fields, Springer, 1977, Chapter 1
--   (quadratic fields: norm and trace); S. Lang, Algebra, VI §5.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.QuadraticAlgebra {c ℓ} (R : CommutativeRing c ℓ) (A B : CommutativeRing.Carrier R) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
import Relation.Binary.PropositionalEquality as P
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Matrix.Base semiring using (I; Matrix)
open import Algebra.FiniteFree R hiding (_⊙_)
import Algebra.FiniteFree R as FF
open import Matrix.Determinant.Two R using (det-2)
open import Matrix.Determinant R using (det)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum)

cc : Fin 2 → Fin 2 → Fin 2 → Carrier
cc zero zero zero = 1#
cc zero zero (suc zero) = 0#
cc zero (suc zero) zero = 0#
cc zero (suc zero) (suc zero) = 1#
cc (suc zero) zero zero = 0#
cc (suc zero) zero (suc zero) = 1#
cc (suc zero) (suc zero) zero = B
cc (suc zero) (suc zero) (suc zero) = A

table : Table 2
table = record { c-const = cc ; one = one′ ; assoc = assoc′ ; one-unit = one-unit′ ; comm = comm′ }
  where
  one′ : El 2
  one′ zero = 1#
  one′ (suc zero) = 0#
  assoc′ : ∀ p q j k → _
  assoc′ zero zero zero zero = solve 2 (λ A B → (con (+ 1) :* con (+ 1)) :+ ((con (+ 0) :* con (+ 0)) :+ con (+ 0)) := (con (+ 1) :* con (+ 1)) :+ ((con (+ 0) :* con (+ 0)) :+ con (+ 0))) refl A B
  assoc′ zero zero zero (suc zero) = solve 2 (λ A B → (con (+ 1) :* con (+ 0)) :+ ((con (+ 0) :* con (+ 1)) :+ con (+ 0)) := (con (+ 1) :* con (+ 0)) :+ ((con (+ 0) :* con (+ 1)) :+ con (+ 0))) refl A B
  assoc′ zero zero (suc zero) zero = solve 2 (λ A B → (con (+ 1) :* con (+ 0)) :+ ((con (+ 0) :* B) :+ con (+ 0)) := (con (+ 0) :* con (+ 1)) :+ ((con (+ 1) :* con (+ 0)) :+ con (+ 0))) refl A B
  assoc′ zero zero (suc zero) (suc zero) = solve 2 (λ A B → (con (+ 1) :* con (+ 1)) :+ ((con (+ 0) :* A) :+ con (+ 0)) := (con (+ 0) :* con (+ 0)) :+ ((con (+ 1) :* con (+ 1)) :+ con (+ 0))) refl A B
  assoc′ zero (suc zero) zero zero = solve 2 (λ A B → (con (+ 0) :* con (+ 1)) :+ ((con (+ 1) :* con (+ 0)) :+ con (+ 0)) := (con (+ 0) :* con (+ 1)) :+ ((con (+ 1) :* con (+ 0)) :+ con (+ 0))) refl A B
  assoc′ zero (suc zero) zero (suc zero) = solve 2 (λ A B → (con (+ 0) :* con (+ 0)) :+ ((con (+ 1) :* con (+ 1)) :+ con (+ 0)) := (con (+ 0) :* con (+ 0)) :+ ((con (+ 1) :* con (+ 1)) :+ con (+ 0))) refl A B
  assoc′ zero (suc zero) (suc zero) zero = solve 2 (λ A B → (con (+ 0) :* con (+ 0)) :+ ((con (+ 1) :* B) :+ con (+ 0)) := (B :* con (+ 1)) :+ ((A :* con (+ 0)) :+ con (+ 0))) refl A B
  assoc′ zero (suc zero) (suc zero) (suc zero) = solve 2 (λ A B → (con (+ 0) :* con (+ 1)) :+ ((con (+ 1) :* A) :+ con (+ 0)) := (B :* con (+ 0)) :+ ((A :* con (+ 1)) :+ con (+ 0))) refl A B
  assoc′ (suc zero) zero zero zero = solve 2 (λ A B → (con (+ 0) :* con (+ 1)) :+ ((con (+ 1) :* con (+ 0)) :+ con (+ 0)) := (con (+ 1) :* con (+ 0)) :+ ((con (+ 0) :* B) :+ con (+ 0))) refl A B
  assoc′ (suc zero) zero zero (suc zero) = solve 2 (λ A B → (con (+ 0) :* con (+ 0)) :+ ((con (+ 1) :* con (+ 1)) :+ con (+ 0)) := (con (+ 1) :* con (+ 1)) :+ ((con (+ 0) :* A) :+ con (+ 0))) refl A B
  assoc′ (suc zero) zero (suc zero) zero = solve 2 (λ A B → (con (+ 0) :* con (+ 0)) :+ ((con (+ 1) :* B) :+ con (+ 0)) := (con (+ 0) :* con (+ 0)) :+ ((con (+ 1) :* B) :+ con (+ 0))) refl A B
  assoc′ (suc zero) zero (suc zero) (suc zero) = solve 2 (λ A B → (con (+ 0) :* con (+ 1)) :+ ((con (+ 1) :* A) :+ con (+ 0)) := (con (+ 0) :* con (+ 1)) :+ ((con (+ 1) :* A) :+ con (+ 0))) refl A B
  assoc′ (suc zero) (suc zero) zero zero = solve 2 (λ A B → (B :* con (+ 1)) :+ ((A :* con (+ 0)) :+ con (+ 0)) := (con (+ 0) :* con (+ 0)) :+ ((con (+ 1) :* B) :+ con (+ 0))) refl A B
  assoc′ (suc zero) (suc zero) zero (suc zero) = solve 2 (λ A B → (B :* con (+ 0)) :+ ((A :* con (+ 1)) :+ con (+ 0)) := (con (+ 0) :* con (+ 1)) :+ ((con (+ 1) :* A) :+ con (+ 0))) refl A B
  assoc′ (suc zero) (suc zero) (suc zero) zero = solve 2 (λ A B → (B :* con (+ 0)) :+ ((A :* B) :+ con (+ 0)) := (B :* con (+ 0)) :+ ((A :* B) :+ con (+ 0))) refl A B
  assoc′ (suc zero) (suc zero) (suc zero) (suc zero) = solve 2 (λ A B → (B :* con (+ 1)) :+ ((A :* A) :+ con (+ 0)) := (B :* con (+ 1)) :+ ((A :* A) :+ con (+ 0))) refl A B
  one-unit′ : ∀ k j → _
  one-unit′ zero zero = solve 2 (λ A B → (con (+ 1) :* con (+ 1)) :+ ((con (+ 0) :* con (+ 0)) :+ con (+ 0)) := con (+ 1)) refl A B
  one-unit′ zero (suc zero) = solve 2 (λ A B → (con (+ 1) :* con (+ 0)) :+ ((con (+ 0) :* B) :+ con (+ 0)) := con (+ 0)) refl A B
  one-unit′ (suc zero) zero = solve 2 (λ A B → (con (+ 1) :* con (+ 0)) :+ ((con (+ 0) :* con (+ 1)) :+ con (+ 0)) := con (+ 0)) refl A B
  one-unit′ (suc zero) (suc zero) = solve 2 (λ A B → (con (+ 1) :* con (+ 1)) :+ ((con (+ 0) :* A) :+ con (+ 0)) := con (+ 1)) refl A B
  comm′ : ∀ i j k → _
  comm′ zero zero zero = reflexive P.refl
  comm′ zero zero (suc zero) = reflexive P.refl
  comm′ zero (suc zero) zero = reflexive P.refl
  comm′ zero (suc zero) (suc zero) = reflexive P.refl
  comm′ (suc zero) zero zero = reflexive P.refl
  comm′ (suc zero) zero (suc zero) = reflexive P.refl
  comm′ (suc zero) (suc zero) zero = reflexive P.refl
  comm′ (suc zero) (suc zero) (suc zero) = reflexive P.refl

------------------------------------------------------------------------
-- Elements u + vθ, their regular representation, trace, norm, conjugate

infixl 7 _⊙_
_⊙_ : El 2 → El 2 → El 2
_⊙_ = FF._⊙_ table

quad : Carrier → Carrier → El 2
quad u v zero = u
quad u v (suc zero) = v

private
  M-quad₀₀ : ∀ u v → M table (quad u v) zero zero ≈ u
  M-quad₀₀ u v = solve 2 (λ u v → u :* con (+ 1) :+ (v :* con (+ 0) :+ con (+ 0)) := u) refl u v
  M-quad₀₁ : ∀ u v → M table (quad u v) zero (suc zero) ≈ B * v
  M-quad₀₁ u v = trans (solve 3 (λ u v b → u :* con (+ 0) :+ (v :* b :+ con (+ 0)) := b :* v) refl u v B) refl
  M-quad₁₀ : ∀ u v → M table (quad u v) (suc zero) zero ≈ v
  M-quad₁₀ u v = solve 2 (λ u v → u :* con (+ 0) :+ (v :* con (+ 1) :+ con (+ 0)) := v) refl u v
  M-quad₁₁ : ∀ u v → M table (quad u v) (suc zero) (suc zero) ≈ u + A * v
  M-quad₁₁ u v = solve 3 (λ u v a → u :* con (+ 1) :+ (v :* a :+ con (+ 0)) := u :+ a :* v) refl u v A

trace-quad : ∀ u v → trace table (quad u v) ≈ u + u + A * v
trace-quad u v = trans (+-cong (M-quad₀₀ u v) (trans (+-identityʳ _) (M-quad₁₁ u v)))
  (solve 3 (λ u v a → u :+ (u :+ a :* v) := u :+ u :+ a :* v) refl u v A)

norm-quad : ∀ u v → norm table (quad u v) ≈ u * u + A * (u * v) + - (B * (v * v))
norm-quad u v = trans (det-2 (M table (quad u v)))
  (trans (+-cong (*-cong (M-quad₀₀ u v) (M-quad₁₁ u v)) (-‿cong (*-cong (M-quad₀₁ u v) (M-quad₁₀ u v))))
    (solve 4 (λ u v a b → u :* (u :+ a :* v) :+ :- ((b :* v) :* v) := u :* u :+ a :* (u :* v) :+ :- (b :* (v :* v))) refl u v A B))

-- The conjugate of u + vθ is (u + A v) − vθ.
conj : El 2 → El 2
conj z = quad (z zero + A * z (suc zero)) (- z (suc zero))

-- Product: (u + vθ)(x + yθ) = (ux + B v y) + (uy + vx + A v y) θ.
quad-mul : ∀ u v x y k → (quad u v ⊙ quad x y) k ≈ quad (u * x + B * (v * y)) (u * y + v * x + A * (v * y)) k
quad-mul u v x y zero = trans (+-cong (*-congʳ (M-quad₀₀ u v)) (trans (+-identityʳ _) (*-congʳ (M-quad₀₁ u v))))
  (solve 5 (λ u v x y b → u :* x :+ (b :* v) :* y := u :* x :+ b :* (v :* y)) refl u v x y B)
quad-mul u v x y (suc zero) = trans (+-cong (*-congʳ (M-quad₁₀ u v)) (trans (+-identityʳ _) (*-congʳ (M-quad₁₁ u v))))
  (solve 5 (λ u v x y a → v :* x :+ (u :+ a :* v) :* y := u :* y :+ v :* x :+ a :* (v :* y)) refl u v x y A)

-- z · z̄ = N z: the θ-coordinate cancels.
conj-product₀ : ∀ u v → (quad u v ⊙ conj (quad u v)) zero ≈ u * u + A * (u * v) + - (B * (v * v))
conj-product₀ u v = trans (quad-mul u v (u + A * v) (- v) zero)
  (solve 4 (λ u v a b → u :* (u :+ a :* v) :+ b :* (v :* :- v) := u :* u :+ a :* (u :* v) :+ :- (b :* (v :* v))) refl u v A B)

conj-product₁ : ∀ u v → (quad u v ⊙ conj (quad u v)) (suc zero) ≈ 0#
conj-product₁ u v = trans (quad-mul u v (u + A * v) (- v) (suc zero))
  (solve 3 (λ u v a → u :* :- v :+ v :* (u :+ a :* v) :+ a :* (v :* :- v) := con (+ 0)) refl u v A)

conj-conj : ∀ u v k → conj (conj (quad u v)) k ≈ quad u v k
conj-conj u v zero = solve 3 (λ u v a → (u :+ a :* v) :+ a :* :- v := u) refl u v A
conj-conj u v (suc zero) = solve 1 (λ v → :- :- v := v) refl v

norm-conj : ∀ u v → norm table (conj (quad u v)) ≈ norm table (quad u v)
norm-conj u v = trans (norm-quad (u + A * v) (- v)) (trans
  (solve 4 (λ u v a b → (u :+ a :* v) :* (u :+ a :* v) :+ a :* ((u :+ a :* v) :* :- v) :+ :- (b :* (:- v :* :- v)) := u :* u :+ a :* (u :* v) :+ :- (b :* (v :* v))) refl u v A B)
  (sym (norm-quad u v)))

-- The discriminant of the basis (1, θ): det (Tr(eᵢ eⱼ)) = A² + 4B.
basis : Fin 2 → El 2
basis zero = quad 1# 0#
basis (suc zero) = quad 0# 1#

disc : Carrier
disc = det (λ i j → trace table (basis i ⊙ basis j))

tr-quad-mul : ∀ u v x y → trace table (quad u v ⊙ quad x y) ≈ (u * x + B * (v * y)) + (u * x + B * (v * y)) + A * (u * y + v * x + A * (v * y))
tr-quad-mul u v x y = trans (trace-cong table (quad-mul u v x y)) (trace-quad _ _)

disc-quad : disc ≈ A * A + (1# + 1# + 1# + 1#) * B
disc-quad = trans (det-2 G) (trans
  (+-cong (*-cong (tr-quad-mul 1# 0# 1# 0#) (tr-quad-mul 0# 1# 0# 1#)) (-‿cong (*-cong (tr-quad-mul 1# 0# 0# 1#) (tr-quad-mul 0# 1# 1# 0#))))
  (solve 2 (λ a b → ((con (+ 1) :* con (+ 1) :+ b :* (con (+ 0) :* con (+ 0))) :+ (con (+ 1) :* con (+ 1) :+ b :* (con (+ 0) :* con (+ 0))) :+ a :* (con (+ 1) :* con (+ 0) :+ con (+ 0) :* con (+ 1) :+ a :* (con (+ 0) :* con (+ 0)))) :* ((con (+ 0) :* con (+ 0) :+ b :* (con (+ 1) :* con (+ 1))) :+ (con (+ 0) :* con (+ 0) :+ b :* (con (+ 1) :* con (+ 1))) :+ a :* (con (+ 0) :* con (+ 1) :+ con (+ 1) :* con (+ 0) :+ a :* (con (+ 1) :* con (+ 1)))) :+ :- (((con (+ 1) :* con (+ 0) :+ b :* (con (+ 0) :* con (+ 1))) :+ (con (+ 1) :* con (+ 0) :+ b :* (con (+ 0) :* con (+ 1))) :+ a :* (con (+ 1) :* con (+ 1) :+ con (+ 0) :* con (+ 0) :+ a :* (con (+ 0) :* con (+ 1)))) :* ((con (+ 0) :* con (+ 1) :+ b :* (con (+ 1) :* con (+ 0))) :+ (con (+ 0) :* con (+ 1) :+ b :* (con (+ 1) :* con (+ 0))) :+ a :* (con (+ 0) :* con (+ 0) :+ con (+ 1) :* con (+ 1) :+ a :* (con (+ 1) :* con (+ 0))))) := a :* a :+ (con (+ 1) :+ con (+ 1) :+ con (+ 1) :+ con (+ 1)) :* b) refl A B))
  where
  G : Matrix 2 2
  G i j = trace table (basis i ⊙ basis j)
