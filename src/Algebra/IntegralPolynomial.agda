{-# OPTIONS --safe --without-K #-}
-- Polynomial expressions in one element, and the leading term of det (x·I − C).
--
-- Let φ : R → B be a homomorphism of commutative rings and x ∈ B. An element y ∈ B is a polynomial in x of
-- degree < k over R (`Pol k y`) if y = Σ_{i<k} φ(cᵢ)·xⁱ for some c ∈ Rᵏ, written in Horner form (`value`). It is
-- monic of degree k (`Monic k y`) if y − xᵏ is a polynomial of degree < k.
-- Results:
--   * `Pol` is closed under 0, +, −, multiplication by φ(r) and by x, and grows with k (`pol-≤`);
--   * `pol-mul`: degrees add, Pol (1+a) u → Pol (1+b) v → Pol (1+a+b) (u·v);
--   * `det-pol`: an n × n matrix whose entries have degree ≤ 1 has determinant of degree ≤ n;
--   * `det-monic`: det (x·I − φ∘C) is monic of degree n, for every C ∈ Mat_n(R).
-- The proofs use the Laplace expansion along the first row (`Matrix.LaplaceFirstRow`), by induction on n. No
-- polynomial ring is built: the statements are about elements of B.
-- Reference: S. Lang, Algebra, rev. 3rd ed., GTM 211, Springer, 2002, Chapter XIV, §3 (the characteristic
--   polynomial is monic of degree n); Mathlib `Matrix.charpoly_monic`
--   (Mathlib/LinearAlgebra/Matrix/Charpoly/Coeff.lean, 35ec9f9683d3b0b7779e3c3cad1eee404e19498b).
open import Algebra.Bundles using (CommutativeRing)
open import Algebra.Morphism.Structures using (IsRingHomomorphism)
module Algebra.IntegralPolynomial {a b ℓa ℓb} (R : CommutativeRing a ℓa) (B : CommutativeRing b ℓb)
  (φ : CommutativeRing.Carrier R → CommutativeRing.Carrier B)
  (hom : IsRingHomomorphism (CommutativeRing.rawRing R) (CommutativeRing.rawRing B) φ)
  (x : CommutativeRing.Carrier B) where

import Level
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Fin.Base as Fin using (Fin; toℕ)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Function.Base using (_∘_)
private
  module R = CommutativeRing R
open CommutativeRing B
open IsRingHomomorphism hom
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋)
open import Matrix.Base semiring using (Matrix; I)
open import Matrix.Determinant B using (det; det-identity)
open import Matrix.LaplaceFirstRow B using (ep; minor; det-first-row)
open import Ring.IntegerSolver B using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)

------------------------------------------------------------------------
-- Polynomials in x

-- Horner form: value c = φ(c₀) + x·(φ(c₁) + x·(…)).
value : ∀ {k} → (Fin k → R.Carrier) → Carrier
value {zero} c = 0#
value {suc k} c = φ (c Fin.zero) + x * value (c ∘ Fin.suc)

Pol : ℕ → Carrier → Set (a Level.⊔ ℓb)
Pol k y = Σ (Fin k → R.Carrier) λ c → y ≈ value c

xpow : ℕ → Carrier
xpow zero = 1#
xpow (suc k) = x * xpow k

Monic : ℕ → Carrier → Set (a Level.⊔ ℓb)
Monic k y = Pol k (y - xpow k)

pol-resp : ∀ {k u v} → u ≈ v → Pol k u → Pol k v
pol-resp e (c , h) = c , trans (sym e) h

pol-zero : ∀ k → Pol k 0#
pol-zero zero = (λ ()) , refl
pol-zero (suc k) with pol-zero k
... | c , h = (λ { Fin.zero → R.0# ; (Fin.suc i) → c i }) ,
  sym (trans (+-cong 0#-homo (trans (*-congˡ (sym h)) (zeroʳ x))) (+-identityˡ 0#))

pol-add : ∀ {k u v} → Pol k u → Pol k v → Pol k (u + v)
pol-add {zero} (c , h) (d , g) = (λ ()) , trans (+-cong h g) (+-identityˡ 0#)
pol-add {suc k} {u} {v} (c , h) (d , g) with pol-add {k} (c ∘ Fin.suc , refl) (d ∘ Fin.suc , refl)
... | e , f = (λ { Fin.zero → c Fin.zero R.+ d Fin.zero ; (Fin.suc i) → e i }) , (begin
  u + v ≈⟨ +-cong h g ⟩
  (φ (c Fin.zero) + x * value (c ∘ Fin.suc)) + (φ (d Fin.zero) + x * value (d ∘ Fin.suc))
    ≈⟨ solve 5 (λ p q y s t → (p :+ y :* s) :+ (q :+ y :* t) := (p :+ q) :+ y :* (s :+ t)) refl _ _ x _ _ ⟩
  (φ (c Fin.zero) + φ (d Fin.zero)) + x * (value (c ∘ Fin.suc) + value (d ∘ Fin.suc))
    ≈⟨ +-cong (sym (+-homo _ _)) (*-congˡ f) ⟩
  φ (c Fin.zero R.+ d Fin.zero) + x * value e ∎)

pol-scale : ∀ {k u} r → Pol k u → Pol k (φ r * u)
pol-scale {zero} r (c , h) = (λ ()) , trans (*-congˡ h) (zeroʳ _)
pol-scale {suc k} {u} r (c , h) with pol-scale {k} r (c ∘ Fin.suc , refl)
... | e , f = (λ { Fin.zero → r R.* c Fin.zero ; (Fin.suc i) → e i }) , (begin
  φ r * u ≈⟨ *-congˡ h ⟩
  φ r * (φ (c Fin.zero) + x * value (c ∘ Fin.suc))
    ≈⟨ solve 4 (λ p q y s → p :* (q :+ y :* s) := p :* q :+ y :* (p :* s)) refl _ _ x _ ⟩
  φ r * φ (c Fin.zero) + x * (φ r * value (c ∘ Fin.suc)) ≈⟨ +-cong (sym (*-homo _ _)) (*-congˡ f) ⟩
  φ (r R.* c Fin.zero) + x * value e ∎)

pol-neg : ∀ {k u} → Pol k u → Pol k (- u)
pol-neg {u = u} p = pol-resp (trans (*-congʳ (trans (-‿homo R.1#) (-‿cong 1#-homo)))
  (solve 1 (λ y → (:- con (+ 1)) :* y := :- y) refl u)) (pol-scale (R.- R.1#) p)

pol-x : ∀ {k u} → Pol k u → Pol (suc k) (x * u)
pol-x {u = u} (c , h) = (λ { Fin.zero → R.0# ; (Fin.suc i) → c i }) ,
  sym (trans (+-cong 0#-homo (*-congˡ (sym h))) (+-identityˡ _))

pol-const : ∀ {k} r → Pol (suc k) (φ r)
pol-const {k} r = pol-resp (*-identityʳ _) (pol-scale r (pol-one k))
  where
  pol-one : ∀ k → Pol (suc k) 1#
  pol-one k with pol-zero k
  ... | c , h = (λ { Fin.zero → R.1# ; (Fin.suc i) → c i }) ,
    sym (trans (+-cong 1#-homo (trans (*-congˡ (sym h)) (zeroʳ x))) (+-identityʳ 1#))

pol-≤ : ∀ {k m u} → k ≤ m → Pol k u → Pol m u
pol-≤ {m = m} z≤n (c , h) = pol-resp (sym h) (pol-zero m)
pol-≤ {u = u} (s≤s k≤m) (c , h) with pol-≤ k≤m (c ∘ Fin.suc , refl)
... | e , f = (λ { Fin.zero → c Fin.zero ; (Fin.suc i) → e i }) , trans h (+-congˡ (*-congˡ f))

pol-mul : ∀ {i j u v} → Pol (suc i) u → Pol (suc j) v → Pol (suc (i ℕ.+ j)) (u * v)
pol-mul {zero} {j} {u} {v} (c , h) q = pol-resp (*-congʳ (sym (trans h (trans (+-congˡ (zeroʳ x)) (+-identityʳ _)))))
  (pol-scale (c Fin.zero) q)
pol-mul {suc i} {j} {u} {v} (c , h) q =
  pol-resp (begin
    φ (c Fin.zero) * v + x * (value (c ∘ Fin.suc) * v)
      ≈⟨ solve 4 (λ p y s t → p :* t :+ y :* (s :* t) := (p :+ y :* s) :* t) refl _ x _ v ⟩
    (φ (c Fin.zero) + x * value (c ∘ Fin.suc)) * v ≈⟨ *-congʳ (sym h) ⟩
    u * v ∎)
  (pol-add (pol-≤ (s≤s (NP.m≤n+m j (suc i))) (pol-scale (c Fin.zero) q))
           (pol-x (pol-mul {i} {j} (c ∘ Fin.suc , refl) q)))

pol-sum : ∀ {k n} (f : Fin n → Carrier) → (∀ i → Pol k (f i)) → Pol k (sum f)
pol-sum {k} {zero} f h = pol-zero k
pol-sum {k} {suc n} f h = pol-add (h Fin.zero) (pol-sum (f ∘ Fin.suc) (h ∘ Fin.suc))

pol-ep : ∀ {k u} m → Pol k u → Pol k (ep m * u)
pol-ep {u = u} zero p = pol-resp (sym (*-identityˡ u)) p
pol-ep {u = u} (suc m) p = pol-resp (sym (trans (*-congʳ refl) (sym (-‿distribˡ-* (ep m) u))))
  (pol-neg (pol-ep m p))
  where open import Algebra.Properties.Ring ring using (-‿distribˡ-*)

pol-xpow : ∀ k → Pol (suc k) (xpow k)
pol-xpow zero = pol-resp 1#-homo (pol-const R.1#)
pol-xpow (suc k) = pol-x (pol-xpow k)

monic-pol : ∀ {k y} → Monic k y → Pol (suc k) y
monic-pol {k} {y} p = pol-resp (solve 2 (λ s t → (s :- t) :+ t := s) refl y (xpow k))
  (pol-add (pol-≤ (NP.n≤1+n k) p) (pol-xpow k))
  where open import Ring.IntegerSolver B using (_:-_)

------------------------------------------------------------------------
-- Determinants

private
  delta-pol : ∀ {n} (i j : Fin n) → Σ R.Carrier λ e → I i j ≈ φ e
  delta-pol Fin.zero Fin.zero = R.1# , sym 1#-homo
  delta-pol Fin.zero (Fin.suc j) = R.0# , sym 0#-homo
  delta-pol (Fin.suc i) Fin.zero = R.0# , sym 0#-homo
  delta-pol (Fin.suc i) (Fin.suc j) = delta-pol i j

-- det of a matrix whose entries have degree ≤ 1 has degree ≤ n.
det-pol : ∀ {n} (M : Matrix n n) → (∀ i j → Pol 2 (M i j)) → Pol (suc n) (det M)
det-pol {zero} M h = pol-resp (trans 1#-homo (sym (det-identity 0))) (pol-const R.1#)
det-pol {suc n} M h = pol-resp (sym (det-first-row M))
  (pol-sum _ λ c → pol-ep (toℕ c) (pol-mul {1} {n} (h Fin.zero c) (det-pol (minor c M) (λ i j → h _ _))))

-- x·I − φ∘C.
shift : ∀ {n} → (Fin n → Fin n → R.Carrier) → Matrix n n
shift C i j = x * I i j + - φ (C i j)

shift-pol : ∀ {n} (C : Fin n → Fin n → R.Carrier) i j → Pol 2 (shift C i j)
shift-pol C i j with delta-pol i j
... | e , g = (λ { Fin.zero → R.- C i j ; (Fin.suc Fin.zero) → e }) ,
  sym (trans (+-cong (-‿homo (C i j)) (*-congˡ (trans (+-congˡ (zeroʳ x)) (+-identityʳ _))))
    (trans (+-comm _ _) (+-congʳ (*-congˡ (sym g)))))

-- (x − φ c)·d is monic of degree k + 1 if d is monic of degree k.
monic-linear : ∀ {k d} c → Monic k d → Monic (suc k) ((x * 1# + - φ c) * d)
monic-linear {k} {d} c p = pol-resp
  (solve 4 (λ y s t q → y :* (s :- t) :+ (:- q) :* s := (y :* con (+ 1) :+ :- q) :* s :- y :* t) refl x d (xpow k) (φ c))
  (pol-add (pol-x p) (pol-resp (*-congʳ (-‿homo c)) (pol-scale (R.- c) (monic-pol p))))
  where open import Ring.IntegerSolver B using (_:-_)

det-monic : ∀ {n} (C : Fin n → Fin n → R.Carrier) → Monic n (det (shift C))
det-monic {zero} C = pol-resp (sym (trans (+-congʳ (det-identity 0)) (-‿inverseʳ 1#))) (pol-zero 0)
  where open import Ring.IntegerSolver B using (_:-_)
det-monic {suc n} C = pol-resp eq
  (pol-add (monic-linear (C Fin.zero Fin.zero) (det-monic (λ i j → C (Fin.suc i) (Fin.suc j))))
           (pol-sum rest-f (λ c → pol-ep (toℕ (Fin.suc c))
             (pol-mul {0} {n} (off-row c) (det-pol (minor (Fin.suc c) (shift C)) (λ i j → shift-pol C _ _))))))
  where
  open import Ring.IntegerSolver B using (_:-_)
  M = shift C
  off-row : ∀ c → Pol 1 (M Fin.zero (Fin.suc c))
  off-row c = pol-resp (trans (-‿homo _) (sym (trans (+-congʳ (zeroʳ x)) (+-identityˡ _)))) (pol-const (R.- C Fin.zero (Fin.suc c)))
  rest-f : Fin n → Carrier
  rest-f c = ep (toℕ (Fin.suc c)) * (M Fin.zero (Fin.suc c) * det (minor (Fin.suc c) M))
  head = (x * 1# + - φ (C Fin.zero Fin.zero)) * det (minor Fin.zero M)
  eq : (head - xpow (suc n)) + sum rest-f ≈ det M - xpow (suc n)
  eq = begin
    (head - xpow (suc n)) + sum rest-f ≈⟨ solve 3 (λ h p s → (h :- p) :+ s := (con (+ 1) :* h :+ s) :- p) refl head (xpow (suc n)) (sum rest-f) ⟩
    (ep 0 * head + sum rest-f) - xpow (suc n) ≡⟨⟩
    (sum {suc n} (λ c → ep (toℕ c) * (M Fin.zero c * det (minor c M)))) - xpow (suc n) ≈⟨ +-congʳ (sym (det-first-row M)) ⟩
    det M - xpow (suc n) ∎
