{-# OPTIONS --safe --without-K #-}
-- A = JF, where J has an integral left inverse and every vector in
-- the codomain of F has a positive multiple in its image.
module Arithmetic.Saturation where

open import Data.Nat.Base as N using (ℕ; suc)
open import Data.Fin.Base using (zero; suc)
open import Data.Integer.Base using (ℤ; +_; _*_)
import Data.Integer.Properties as Z
open import Data.Product.Base using (Σ; ∃; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing)
open import Matrix.Equivalence Z.+-*-commutativeRing
  using (Equivalent; Invertible; inverse; left; right; left-factor; right-factor; left-invertible; right-invertible; certificate)
open import Matrix.Corner Z.+-*-commutativeRing using (corner; corner-·; corner-cong; corner-I)
open import Integer.Smith using (Smith; no-rows; no-cols; zeros; pivot; Result; smith)
open import Arithmetic.MatrixImage (+ 0) using (module Column; module Block)
open Column using (cons; tail)

scale : ∀ {m} → ℤ → Matrix m 1 → Matrix m 1
scale d Y i j = Y i j * d

linear : ∀ {m n} (A : Matrix m n) d X → A · scale d X ≋ scale d (A · X)
linear A d X i j = trans (sum-cong-≋ (λ l → sym (Z.*-assoc (A i l) (X l j) d)))
  (sym (*-distribʳ-sum d (λ l → A i l * X l j)))

Saturated : ∀ {m n} → Matrix m n → Matrix m 1 → Set
Saturated {n = n} A Y = ∃ λ d → ∃ λ (X : Matrix n 1) → A · X ≋ scale (+ suc d) Y

Full : ∀ {m n} → Matrix m n → Set
Full A = ∀ Y → Saturated A Y

record Split {m n} (A : Matrix m n) (r : ℕ) : Set where
  constructor split
  field
    J : Matrix m r
    P : Matrix r m
    F : Matrix r n
    retract : P · J ≋ I
    factor : J · F ≋ A
    full : Full F

  -- P computes coordinates on the saturation. Cancellation is pointwise.
  recover : ∀ Y → Saturated A Y → J · (P · Y) ≋ Y
  recover Y (d , X , e) i j = Z.*-cancelʳ-≡ (Y′ i j) (Y i j) (+ suc d)
    (trans (sym (linear J (+ suc d) (P · Y) i j))
      (trans (·-cong {A = J} ≋-refl coord i j) back))
    where
    Y′ = J · (P · Y)
    back : (J · (F · X)) i j ≡ Y i j * + suc d
    back = trans (sym (·-assoc J F X i j)) (trans (·-cong {B = X} factor ≋-refl i j) (e i j))
    coord : scale (+ suc d) (P · Y) ≋ F · X
    coord = ≋-trans (≋-sym (linear P (+ suc d) Y))
      (≋-trans (·-cong {A = P} ≋-refl (≋-trans (≋-sym e)
        (≋-trans (·-cong {B = X} (≋-sym factor) ≋-refl) (·-assoc J F X))))
        (≋-trans (≋-sym (·-assoc P J (F · X)))
          (≋-trans (·-cong {B = F · X} retract ≋-refl) (·-identityˡ (F · X)))))

  include : ∀ W → Saturated A (J · W)
  include W = let d , X , e = full W in d , X ,
    ≋-trans (·-cong {B = X} (≋-sym factor) ≋-refl)
      (≋-trans (·-assoc J F X) (≋-trans (·-cong {A = J} ≋-refl e) (linear J (+ suc d) W)))

full-compose : ∀ {m n l} {B : Matrix m n} {A : Matrix n l} → Full B → Full A → Full (B · A)
full-compose {B = B} {A} g f Y =
  let d , X , e = g Y
      c , W , h = f X
      u = + suc d
      v = + suc c
  in (c N.+ d N.* suc c) , W , λ i j →
    trans (·-assoc B A W i j)
      (trans (·-cong {A = B} ≋-refl h i j)
        (trans (linear B v X i j)
          (trans (cong (_* v) (e i j))
            (trans (Z.*-assoc (Y i j) u v) (cong (Y i j *_) (sym (Z.pos-* (suc d) (suc c))))))))

private
  empty : ∀ {m n} {A : Matrix m n} → A ≋ O → Split A 0
  empty e = split O O O (λ ()) (λ i j → sym (e i j)) (λ Y → 0 , O , (λ ()))

  grow : ∀ {m n} d {F : Matrix m n} → Full F → Full (corner (+ suc d) F)
  grow d {F} f Y =
    let c , X , e = f (tail Y)
        u = + suc d
        v = + suc c
        W = cons (Y zero zero * v) (scale u X)
    in (d N.+ c N.* suc d) , W , ≋-trans (C.split W) (step c X e)
    where
    module C = Block (+ suc d) F ≋-refl
    step : ∀ c X → F · X ≋ scale (+ suc c) (tail Y) →
      C.out (cons (Y zero zero * + suc c) (scale (+ suc d) X)) ≋ scale (+ suc (d N.+ c N.* suc d)) Y
    step c X e zero zero = trans (Z.*-comm (+ suc d) (Y zero zero * + suc c))
      (trans (Z.*-assoc (Y zero zero) (+ suc c) (+ suc d))
        (cong (Y zero zero *_) (sym (Z.pos-* (suc c) (suc d)))))
    step c X e (suc i) j = trans (linear F (+ suc d) X i j)
      (trans (cong (_* + suc d) (e i j))
        (trans (Z.*-assoc (Y (suc i) j) (+ suc c) (+ suc d))
          (cong (Y (suc i) j *_) (sym (Z.pos-* (suc c) (suc d))))))

  extend : ∀ {m n r} {A : Matrix (suc m) (suc n)} d (D : Matrix m n) →
    A ≋ corner (+ suc d) D → Split D r → Split A (suc r)
  extend d D e (split J P F t h f) = split (corner (+ 1) J) (corner (+ 1) P) (corner (+ suc d) F)
    (≋-trans (corner-· (+ 1) (+ 1) P J) (≋-trans (corner-cong refl t) corner-I))
    (≋-trans (corner-· (+ 1) (+ suc d) J F)
      (≋-trans (corner-cong (Z.*-identityˡ (+ suc d)) h) (≋-sym e)))
    (grow d {F} f)

pivots : ∀ {m n} {D : Matrix m n} → Smith D → ℕ
pivots (no-rows _) = 0
pivots (no-cols _) = 0
pivots (zeros _ _) = 0
pivots (pivot _ _ _ _ s) = suc (pivots s)

diagonal : ∀ {m n} {D : Matrix m n} (s : Smith D) → Split D (pivots s)
diagonal (no-rows D) = empty (λ ())
diagonal (no-cols D) = empty (λ i ())
diagonal (zeros D e) = empty e
diagonal (pivot d D e dv s) = extend d D e (diagonal s)

private
  cancel-left : ∀ {m n} {U : Matrix m m} (u : Invertible U) (X : Matrix m n) →
    inverse u · (U · X) ≋ X
  cancel-left {U = U} u X = ≋-trans (≋-sym (·-assoc (inverse u) U X))
    (≋-trans (·-cong {B = X} (left u) ≋-refl) (·-identityˡ X))

  cancel-right : ∀ {m n} {V : Matrix n n} (v : Invertible V) (X : Matrix m n) →
    X · V · inverse v ≋ X
  cancel-right {V = V} v X = ≋-trans (·-assoc X V (inverse v))
    (≋-trans (·-cong {A = X} ≋-refl (right v)) (·-identityʳ X))

transport : ∀ {m n r} {A D : Matrix m n} → Equivalent A D → Split D r → Split A r
transport {A = A} s (split J P F t h f) = split (E · J) (P · U) (F · W) back fac
  (full-compose {B = F} {W} f (λ Y → 0 , V · Y , λ i j →
    trans (cancel-left v Y i j) (sym (Z.*-identityʳ (Y i j)))))
  where
  U = left-factor s
  V = right-factor s
  u = left-invertible s
  v = right-invertible s
  E = inverse u
  W = inverse v

  back : (P · U) · (E · J) ≋ I
  back = ≋-trans (≋-sym (·-assoc (P · U) E J))
    (≋-trans (·-cong {B = J} (cancel-right u P) ≋-refl) t)

  core : (E · J) · F ≋ A · V
  core = ≋-trans (·-assoc E J F)
    (≋-trans (·-cong {A = E} ≋-refl (≋-trans h (≋-trans (≋-sym (certificate s)) (·-assoc U A V))))
      (cancel-left u (A · V)))

  fac : (E · J) · (F · W) ≋ A
  fac = ≋-trans (≋-sym (·-assoc (E · J) F W))
    (≋-trans (·-cong {B = W} core ≋-refl) (cancel-right v A))

from-result : ∀ {m n} {A : Matrix m n} (s : Result A) → Split A (pivots (Result.normal s))
from-result s = transport (Result.equivalent s) (diagonal (Result.normal s))

saturate : ∀ {m n} (A : Matrix m n) → Split A (pivots (Result.normal (smith A)))
saturate A = from-result (smith A)

-- If every output row has a pivot, keep the ambient coordinates.
-- This avoids applying an unnecessary change of basis to the next map.
private
  open import Data.Maybe.Base using (Maybe; just; nothing)

  full-diagonal : ∀ {m n} {D : Matrix m n} → Smith D → Maybe (Full D)
  full-diagonal (no-rows D) = just (λ _ → 0 , O , (λ ()))
  full-diagonal (no-cols {m = N.zero} D) = just (λ _ → 0 , O , (λ ()))
  full-diagonal (no-cols {m = suc _} D) = nothing
  full-diagonal (zeros {m = N.zero} D _) = just (λ _ → 0 , O , (λ ()))
  full-diagonal (zeros {m = suc _} D _) = nothing
  full-diagonal (pivot d D e dv s) with full-diagonal s
  ... | nothing = nothing
  ... | just f = just λ Y → let c , X , w = grow d {D} f Y in
    c , X , ≋-trans (·-cong {B = X} e ≋-refl) w

  ambient : ∀ {m n} {A D : Matrix m n} → Equivalent A D → Full D → Split A m
  ambient {A = A} s f = split I I A (·-identityˡ I) (·-identityˡ A) lift
    where
    U = left-factor s
    V = right-factor s
    u = left-invertible s
    E = inverse u
    lift : Full A
    lift Y = let d , X , e = f (U · Y) in d , V · X ,
      ≋-trans (≋-sym (cancel-left u (A · (V · X))))
        (≋-trans (·-cong {A = E} ≋-refl
          (≋-trans (≋-sym (·-assoc U A (V · X)))
            (≋-trans (≋-sym (·-assoc (U · A) V X))
              (≋-trans (·-cong {B = X} (certificate s) ≋-refl) e))))
          (≋-trans (linear E (+ suc d) (U · Y))
            (λ i j → cong (_* + suc d) (cancel-left u Y i j))))

basis : ∀ {m n} {A : Matrix m n} → Result A → Σ ℕ (Split A)
basis s with full-diagonal (Result.normal s)
... | just f = _ , ambient (Result.equivalent s) f
... | nothing = _ , from-result s
