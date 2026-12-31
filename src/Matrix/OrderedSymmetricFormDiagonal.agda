{-# OPTIONS --safe --without-K #-}
-- The bilinear form of a matrix over a discrete ordered field and its
-- diagonalisations.
--   bil G x y = xᵀGy, with the laws required by `Matrix.OrderedSymmetricForm`
--   bil-pull : xᵀ(E G Eᵀ)y = (xᵀE) G (yᵀE)ᵀ, E rectangular
--   diagonal-bil : G = L·diag(d)·Lᵀ implies xᵀGy = Σⱼ dⱼ (xᵀL)ⱼ (yᵀL)ⱼ
--   one-positive-reverse : if at most one dⱼ is positive and xᵀGx > 0 then
--                          (xᵀGx)(yᵀGy) ≤ (xᵀGy)²
-- The last uses the coordinate (xᵀL)ⱼ₀ of the positive weight as the linear
-- functional of `reverse-cauchy-schwarz`; L need not be square or invertible.
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts; module Form)

module Matrix.OrderedSymmetricFormDiagonal (K : DiscreteOrderedField) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Fin.Properties using () renaming (_≟_ to _≟ᶠ_)
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open Facts K
open import Matrix.Base (CommutativeRing.semiring commutativeRing) using (sum; sum-cong-≋; ∑-comm; *-distribˡ-sum; *-distribʳ-sum)
open import Algebra.Properties.CommutativeMonoid.Sum (CommutativeRing.+-commutativeMonoid commutativeRing) using (∑-distrib-+)
open ≡-Reasoning

private
  variable m n : ℕ

dot : (Fin n → Carrier) → (Fin n → Carrier) → Carrier
dot a b = sum (λ i → a i * b i)

dot-congˡ : ∀ {a a′ : Fin n → Carrier} b → (∀ i → a i ≡ a′ i) → dot a b ≡ dot a′ b
dot-congˡ {n} b e = sum-cong-≋ {n} (λ i → cong (_* b i) (e i))

dot-congʳ : ∀ (a : Fin n → Carrier) {b b′} → (∀ i → b i ≡ b′ i) → dot a b ≡ dot a b′
dot-congʳ {n} a e = sum-cong-≋ {n} (λ i → cong (a i *_) (e i))

dot-comm : (a b : Fin n → Carrier) → dot a b ≡ dot b a
dot-comm {n} a b = sum-cong-≋ {n} (λ i → *-comm (a i) (b i))

dot-+ˡ : (a a′ b : Fin n → Carrier) → dot (λ i → a i + a′ i) b ≡ dot a b + dot a′ b
dot-+ˡ {n} a a′ b = trans (sum-cong-≋ {n} (λ i → distribʳ (b i) (a i) (a′ i)))
  (∑-distrib-+ {n} (λ i → a i * b i) (λ i → a′ i * b i))

dot-*ˡ : ∀ s (a b : Fin n → Carrier) → dot (λ i → s * a i) b ≡ s * dot a b
dot-*ˡ {n} s a b = trans (sum-cong-≋ {n} (λ i → *-assoc s (a i) (b i))) (sym (*-distribˡ-sum {n} s (λ i → a i * b i)))

-- (aᵀM)·b = a·(M b).
dot-assoc : (a : Fin m → Carrier) (M : Fin m → Fin n → Carrier) (b : Fin n → Carrier) →
  dot (λ k → dot a (λ j → M j k)) b ≡ dot a (λ j → dot (M j) b)
dot-assoc {m} {n} a M b = begin
  sum (λ k → sum (λ j → a j * M j k) * b k)    ≡⟨ sum-cong-≋ {n} (λ k → *-distribʳ-sum {m} (b k) (λ j → a j * M j k)) ⟩
  sum (λ k → sum (λ j → a j * M j k * b k))    ≡⟨ ∑-comm {n} {m} (λ k j → a j * M j k * b k) ⟩
  sum (λ j → sum (λ k → a j * M j k * b k))    ≡⟨ sum-cong-≋ {m} (λ j → sum-cong-≋ {n} (λ k → *-assoc (a j) (M j k) (b k))) ⟩
  sum (λ j → sum (λ k → a j * (M j k * b k)))  ≡⟨ sum-cong-≋ {m} (λ j → sym (*-distribˡ-sum {n} (a j) (λ k → M j k * b k))) ⟩
  sum (λ j → a j * sum (λ k → M j k * b k))    ∎

Symmetric : (Fin n → Fin n → Carrier) → Set
Symmetric G = ∀ i k → G i k ≡ G k i

bil : (Fin n → Fin n → Carrier) → (Fin n → Carrier) → (Fin n → Carrier) → Carrier
bil G x y = dot x (λ i → dot (G i) y)

form : (Fin n → Fin n → Carrier) → (Fin n → Carrier) → Carrier
form G x = bil G x x

_⊕_ : (Fin n → Carrier) → (Fin n → Carrier) → Fin n → Carrier
(x ⊕ y) i = x i + y i

_⊙_ : Carrier → (Fin n → Carrier) → Fin n → Carrier
(s ⊙ x) i = s * x i

bil-sym : (G : Fin n → Fin n → Carrier) → Symmetric G → ∀ x y → bil G x y ≡ bil G y x
bil-sym G s x y = begin
  dot x (λ i → dot (G i) y)            ≡⟨ sym (dot-assoc x G y) ⟩
  dot (λ k → dot x (λ i → G i k)) y    ≡⟨ dot-comm (λ k → dot x (λ i → G i k)) y ⟩
  dot y (λ k → dot x (λ i → G i k))    ≡⟨ dot-congʳ y (λ k → trans (dot-comm x _) (dot-congˡ x (λ i → s i k))) ⟩
  dot y (λ k → dot (G k) x)            ∎

-- The laws of `Matrix.SymmetricForm` for a symmetric matrix.
module MatrixForm {n} (G : Fin n → Fin n → Carrier) (s : Symmetric G) =
  Form.On K {V = Fin n → Carrier} _⊕_ _⊙_ (bil G) (bil-sym G s)
    (λ x y z → dot-+ˡ x y (λ i → dot (G i) z))
    (λ t x z → dot-*ˡ t x (λ i → dot (G i) z))

coord : (Fin n → Fin m → Carrier) → (Fin n → Carrier) → Fin m → Carrier
coord L x j = dot x (λ i → L i j)

-- `pull E G` is E·G·Eᵀ, the Gram matrix of the rows of E.
pull : (Fin m → Fin n → Carrier) → (Fin n → Fin n → Carrier) → Fin m → Fin m → Carrier
pull E G i k = bil G (E i) (E k)

bil-pull : (E : Fin m → Fin n → Carrier) (G : Fin n → Fin n → Carrier) →
  ∀ x y → bil (pull E G) x y ≡ bil G (coord E x) (coord E y)
bil-pull {m} {n} E G x y = sym (trans (dot-assoc x E (λ r → dot (G r) (coord E y))) (dot-congʳ x row))
  where
  W : Fin n → Fin m → Carrier
  W r k = dot (G r) (E k)
  column : ∀ r → dot (G r) (coord E y) ≡ dot (W r) y
  column r = begin
    dot (G r) (coord E y)          ≡⟨ dot-comm (G r) (coord E y) ⟩
    dot (coord E y) (G r)          ≡⟨ dot-assoc y E (G r) ⟩
    dot y (λ k → dot (E k) (G r))  ≡⟨ dot-congʳ y (λ k → dot-comm (E k) (G r)) ⟩
    dot y (W r)                    ≡⟨ dot-comm y (W r) ⟩
    dot (W r) y                    ∎
  row : ∀ i → dot (E i) (λ r → dot (G r) (coord E y)) ≡ dot (pull E G i) y
  row i = begin
    dot (E i) (λ r → dot (G r) (coord E y))  ≡⟨ dot-congʳ (E i) column ⟩
    dot (E i) (λ r → dot (W r) y)            ≡⟨ sym (dot-assoc (E i) W y) ⟩
    dot (λ k → dot (E i) (λ r → W r k)) y    ∎

------------------------------------------------------------------------
-- Diagonalisations.

Factors : (Fin n → Fin n → Carrier) → (Fin n → Fin m → Carrier) → (Fin m → Carrier) → Set
Factors G L d = ∀ i k → G i k ≡ sum (λ j → L i j * d j * L k j)

factors-sym : {G : Fin n → Fin n → Carrier} {L : Fin n → Fin m → Carrier} {d : Fin m → Carrier} → Factors G L d → Symmetric G
factors-sym {m = m} {L = L} {d} f i k = trans (f i k) (trans (sum-cong-≋ {m} (λ j → swap (L i j) (d j) (L k j))) (sym (f k i)))
  where
  swap : ∀ p q r → p * q * r ≡ r * q * p
  swap p q r = trans (*-comm (p * q) r) (trans (cong (r *_) (*-comm p q)) (sym (*-assoc r q p)))

diagonal-bil : {G : Fin n → Fin n → Carrier} {L : Fin n → Fin m → Carrier} {d : Fin m → Carrier} → Factors G L d →
  ∀ x y → bil G x y ≡ sum (λ j → coord L x j * (d j * coord L y j))
diagonal-bil {n} {m} {G} {L} {d} f x y = trans (dot-congʳ x row) (sym (dot-assoc x L (λ j → d j * coord L y j)))
  where
  row : ∀ i → dot (G i) y ≡ dot (L i) (λ j → d j * coord L y j)
  row i = begin
    dot (G i) y
      ≡⟨ dot-congˡ y (λ k → trans (f i k) (sum-cong-≋ {m} (λ j → *-assoc (L i j) (d j) (L k j)))) ⟩
    dot (λ k → dot (L i) (λ j → d j * L k j)) y
      ≡⟨ dot-assoc (L i) (λ j k → d j * L k j) y ⟩
    dot (L i) (λ j → dot (λ k → d j * L k j) y)
      ≡⟨ dot-congʳ (L i) (λ j → trans (dot-*ˡ (d j) (λ k → L k j) y) (cong (d j *_) (dot-comm (λ k → L k j) y))) ⟩
    dot (L i) (λ j → d j * coord L y j) ∎

sum-nonpos : ∀ k (f : Fin k → Carrier) → (∀ i → f i ≤ 0#) → sum f ≤ 0#
sum-nonpos zero f h = ≤-refl
sum-nonpos (suc k) f h = subst (sum f ≤_) (+-identityˡ 0#)
  (+-mono (h fzero) (sum-nonpos k (λ i → f (fsuc i)) (λ i → h (fsuc i))))

-- At most one positive weight, at j₀.
one-positive-reverse : {G : Fin n → Fin n → Carrier} {L : Fin n → Fin m → Carrier} {d : Fin m → Carrier} → Factors G L d →
  (j₀ : Fin m) → (∀ j → j ≢ j₀ → d j ≤ 0#) →
  ∀ x y → 0# < form G x → form G x * form G y ≤ bil G x y * bil G x y
one-positive-reverse {n} {m} {G} {L} {d} f j₀ rest =
  MatrixForm.Reverse.reverse-cauchy-schwarz G (factors-sym {L = L} {d} f)
    (λ x → coord L x j₀)
    (λ x y → dot-+ˡ x y (λ i → L i j₀))
    (λ s x → dot-*ˡ s x (λ i → L i j₀))
    on-kernel
  where
  on-kernel : ∀ v → coord L v j₀ ≡ 0# → form G v ≤ 0#
  on-kernel v e = subst (_≤ 0#) (sym (diagonal-bil {L = L} {d} f v v)) (sum-nonpos m _ term)
    where
    term : ∀ j → coord L v j * (d j * coord L v j) ≤ 0#
    term j with j ≟ᶠ j₀
    ... | yes refl = ≤-reflexive (trans (cong (_* (d j * coord L v j)) e) (zeroˡ (d j * coord L v j)))
    ... | no ne = subst (_≤ 0#) (rearrange (coord L v j) (d j)) (*-nonpos (square-nonneg (coord L v j)) (rest j ne))
      where
      rearrange : ∀ c w → c * c * w ≡ c * (w * c)
      rearrange c w = trans (*-assoc c c w) (cong (c *_) (*-comm c w))
