{-# OPTIONS --safe --without-K #-}
-- A trace bound from a power bound, over a discrete ordered field.
--
--   trace-square-bound : if ‖Mᴸv‖² ≤ μᴸ‖v‖² for every v, with μ > 0 and L > 0,
--                        then (tr M)² ≤ n²μ for an n × n matrix M.
--
-- Proof. Put G(v) = Σ_{0≤i<L} μ^(L−1−i) ‖Mⁱv‖², built by Horner's rule:
-- G₀ = 0, G_{k+1} = μ·G_k + (Mᵏ)ᵀMᵏ. The sum telescopes,
--   μ·G(v) + ‖Mᴸv‖² = G(Mv) + μᴸ‖v‖²,
-- so G(Mv) ≤ μ·G(v). G is positive definite since G(v) ≥ μ^(L−1)‖v‖².
-- `Matrix.OrderedSignedLDL` gives a basis b₁ … bₙ with G(bᵢ, bₖ) = δᵢₖ dᵢ, dᵢ > 0.
-- Let Nᵢ be the bᵢ-coordinate of Mbᵢ, so G(Mbᵢ, bᵢ) = Nᵢdᵢ. Cauchy–Schwarz for G gives
--   Nᵢ²dᵢ² ≤ G(Mbᵢ)·G(bᵢ) ≤ μdᵢ², hence Nᵢ² ≤ μ.
-- The Nᵢ are the diagonal of the matrix of M in this basis, so Σ Nᵢ = tr M
-- (`Matrix.Trace.tr-cyclic`), and Cauchy–Schwarz in ℝⁿ gives (Σ Nᵢ)² ≤ n Σ Nᵢ² ≤ n²μ.
-- No eigenvalues or square roots are used: the bound |eigenvalue| ≤ √μ becomes the
-- bound on the diagonal of M in a G-orthogonal basis.
-- G is the finite form of the adapted (Lyapunov) norm used for linear maps of
-- spectral radius at most √μ; with a finite sum no limit is taken.
open import Matrix.OrderedSymmetricForm using (DiscreteOrderedField; module Facts; module Form)

module Matrix.TraceSquareBound (K : DiscreteOrderedField) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Algebra.Bundles using (CommutativeRing)
open Facts K
open import Matrix.Base (CommutativeRing.semiring commutativeRing)
  using (sum; sum-cong-≋; sum-zero; I; _·_; _ᵀ; _≋_; delta-left; ·-identityʳ; ·-assoc; ·-cong; ≋-refl; *-distribʳ-sum)
open import Matrix.OrderedSymmetricFormDiagonal K
open import Matrix.OrderedSignedLDL K using (Signed; signed; diagonalises; I-sym)
open import Matrix.Trace (CommutativeRing.commutativeSemiring commutativeRing) using (tr; tr-cong; tr-cyclic)
import Probability.Order
open Probability.Order.Properties (CommutativeRing.commutativeSemiring commutativeRing) ordered using (sum-mono)

private
  variable n m : ℕ

Vec : ℕ → Set
Vec n = Fin n → Carrier

-- The matrix A acting on a column vector.
apply : (Fin m → Fin n → Carrier) → Vec n → Vec m
apply A x i = dot (A i) x

norm2 : Vec n → Carrier
norm2 x = dot x x

infixr 8 _^_
_^_ : Carrier → ℕ → Carrier
x ^ zero = 1#
x ^ suc k = x * x ^ k

-- The Gram matrix AᵀA of the columns of A.
gram : (Fin m → Fin n → Carrier) → Fin n → Fin n → Carrier
gram A j k = dot (λ r → A r j) (λ r → A r k)

------------------------------------------------------------------------
-- Vector and form identities.

private
  I-diag : (i : Fin n) → I i i ≡ 1#
  I-diag fzero = refl
  I-diag (fsuc i) = I-diag i

apply-· : (A : Fin m → Fin n → Carrier) (B : Fin n → Fin n → Carrier) (x : Vec n) →
  ∀ i → apply (A · B) x i ≡ apply A (apply B x) i
apply-· A B x i = dot-assoc (A i) B x

apply-I : (x : Vec n) → ∀ i → apply I x i ≡ x i
apply-I x i = delta-left i x

norm2-cong : {x y : Vec n} → (∀ i → x i ≡ y i) → norm2 x ≡ norm2 y
norm2-cong {y = y} e = trans (dot-congˡ _ e) (dot-congʳ y e)

sum-nonneg : (f : Vec n) → (∀ i → 0# ≤ f i) → 0# ≤ sum f
sum-nonneg {n} f h = subst (_≤ sum f) (sum-zero n) (sum-mono h)

norm2-nonneg : (x : Vec n) → 0# ≤ norm2 x
norm2-nonneg x = sum-nonneg _ (λ i → square-nonneg (x i))

dot-zeroʳ : (x : Vec n) → dot x (λ _ → 0#) ≡ 0#
dot-zeroʳ {n} x = trans (sum-cong-≋ {n} (λ i → zeroʳ (x i))) (sum-zero n)

dot-linʳ : ∀ c (x a b : Vec n) → dot x (λ j → c * a j + b j) ≡ c * dot x a + dot x b
dot-linʳ c x a b = begin
  dot x (λ j → c * a j + b j)              ≡⟨ dot-comm x _ ⟩
  dot (λ j → c * a j + b j) x              ≡⟨ dot-+ˡ (λ j → c * a j) b x ⟩
  dot (λ j → c * a j) x + dot b x          ≡⟨ cong₂ _+_ (trans (dot-*ˡ c a x) (cong (c *_) (dot-comm a x))) (dot-comm b x) ⟩
  c * dot x a + dot x b                    ∎
  where open ≡-Reasoning

bil-lin : ∀ c (G H : Fin n → Fin n → Carrier) (x y : Vec n) →
  bil (λ j k → c * G j k + H j k) x y ≡ c * bil G x y + bil H x y
bil-lin c G H x y = trans
  (dot-congʳ x (λ j → trans (dot-+ˡ (λ k → c * G j k) (H j) y) (cong (_+ dot (H j) y) (dot-*ˡ c (G j) y))))
  (dot-linʳ c x (λ j → dot (G j) y) (λ j → dot (H j) y))

bil-gram : (A : Fin m → Fin n → Carrier) (x y : Vec n) → bil (gram A) x y ≡ dot (apply A x) (apply A y)
bil-gram A x y = trans (dot-congʳ x (λ j → dot-assoc (λ r → A r j) A y))
  (trans (sym (dot-assoc x (λ j r → A r j) (apply A y))) (dot-congˡ (apply A y) (λ r → dot-comm x (A r))))

-- Cauchy–Schwarz for the standard dot product.
module DotForm {n} = Form.On K {V = Vec n} _⊕_ _⊙_ dot dot-comm dot-+ˡ dot-*ˡ

dot-cauchy-schwarz : (x y : Vec n) → dot x y * dot x y ≤ norm2 x * norm2 y
dot-cauchy-schwarz = DotForm.Positive.psd-cauchy-schwarz norm2-nonneg

private
  ≤⇒diff-nonneg : ∀ {p q} → p ≤ q → 0# ≤ q - p
  ≤⇒diff-nonneg {p} {q} h = subst (_≤ q - p) (-‿inverseʳ p) (+-monoˡ-≤ (- p) h)

  +-cancelʳ-≤ : ∀ {x y} z → x + z ≤ y + z → x ≤ y
  +-cancelʳ-≤ {x} {y} z h = subst₂ _≤_ (lemma x) (lemma y) (+-monoˡ-≤ (- z) h)
    where
    lemma : ∀ a → a + z + - z ≡ a
    lemma a = solve 2 (λ a z → a :+ z :+ :- z := a) refl a z

------------------------------------------------------------------------
-- The averaged form and the bound.

-- power M k is Mᵏ.
power : (Fin n → Fin n → Carrier) → ℕ → Fin n → Fin n → Carrier
power M zero = I
power M (suc k) = power M k · M

module _ {n : ℕ} (M : Fin n → Fin n → Carrier) (μ : Carrier) (μ>0 : 0# < μ) where

  private
    μ≥0 : 0# ≤ μ
    μ≥0 = <⇒≤ μ>0

  pow : ℕ → Fin n → Fin n → Carrier
  pow = power M

  -- avg k represents v ↦ Σ_{i<k} μ^(k−1−i) ‖Mⁱv‖².
  avg : ℕ → Fin n → Fin n → Carrier
  avg zero j l = 0#
  avg (suc k) j l = μ * avg k j l + gram (pow k) j l

  avg-sym : ∀ k → Symmetric (avg k)
  avg-sym zero j l = refl
  avg-sym (suc k) j l = cong₂ _+_ (cong (μ *_) (avg-sym k j l)) (dot-comm (λ r → pow k r j) (λ r → pow k r l))

  form-zero : (v : Vec n) → form (avg zero) v ≡ 0#
  form-zero v = trans (dot-congʳ v (λ j → trans (dot-comm (λ _ → 0#) v) (dot-zeroʳ v))) (dot-zeroʳ v)

  form-step : ∀ k (v : Vec n) → form (avg (suc k)) v ≡ μ * form (avg k) v + norm2 (apply (pow k) v)
  form-step k v = trans (bil-lin μ (avg k) (gram (pow k)) v v) (cong (μ * form (avg k) v +_) (bil-gram (pow k) v v))

  form-one : (v : Vec n) → form (avg 1) v ≡ norm2 v
  form-one v = trans (form-step zero v)
    (trans (cong₂ _+_ (trans (cong (μ *_) (form-zero v)) (zeroʳ μ)) (norm2-cong (apply-I v))) (+-identityˡ _))

  avg-psd : ∀ k (v : Vec n) → 0# ≤ form (avg k) v
  avg-psd zero v = ≤-reflexive (sym (form-zero v))
  avg-psd (suc k) v = subst₂ _≤_ (+-identityˡ 0#) (sym (form-step k v))
    (+-mono (*-nonneg μ≥0 (avg-psd k v)) (norm2-nonneg (apply (pow k) v)))

  avg-lower : ∀ k (v : Vec n) → μ ^ k * norm2 v ≤ form (avg (suc k)) v
  avg-lower zero v = ≤-reflexive (trans (*-identityˡ _) (sym (form-one v)))
  avg-lower (suc k) v = subst₂ _≤_ (solve 3 (λ a b c → a :* (b :* c) :+ con (ℤ+ 0) := a :* b :* c) refl μ (μ ^ k) (norm2 v))
    (sym (form-step (suc k) v))
    (+-mono (*-mono-nonneg μ≥0 (avg-lower k v)) (norm2-nonneg (apply (pow (suc k)) v)))
    where open import Data.Integer.Base using () renaming (+_ to ℤ+)

  -- μ·G(v) + ‖Mᵏv‖² = G(Mv) + μᵏ‖v‖².
  telescope : ∀ k (v : Vec n) →
    μ * form (avg k) v + norm2 (apply (pow k) v) ≡ form (avg k) (apply M v) + μ ^ k * norm2 v
  telescope zero v = trans (cong₂ _+_ (trans (cong (μ *_) (form-zero v)) (zeroʳ μ)) (norm2-cong (apply-I v)))
    (sym (cong₂ _+_ (form-zero (apply M v)) (*-identityˡ (norm2 v))))
  telescope (suc k) v = begin
    μ * form (avg (suc k)) v + norm2 (apply (pow (suc k)) v)
      ≡⟨ cong₂ (λ g b → μ * g + b) (form-step k v) (norm2-cong (apply-· (pow k) M v)) ⟩
    μ * (μ * form (avg k) v + norm2 (apply (pow k) v)) + b′
      ≡⟨ cong (λ t → μ * t + b′) (telescope k v) ⟩
    μ * (g′ + μ ^ k * norm2 v) + b′
      ≡⟨ solve 5 (λ m g c w b → m :* (g :+ c :* w) :+ b := m :* g :+ b :+ m :* c :* w) refl μ g′ (μ ^ k) (norm2 v) b′ ⟩
    μ * g′ + b′ + μ * μ ^ k * norm2 v
      ≡⟨ cong (_+ μ * μ ^ k * norm2 v) (sym (form-step k (apply M v))) ⟩
    form (avg (suc k)) (apply M v) + μ ^ suc k * norm2 v ∎
    where
    open ≡-Reasoning
    g′ = form (avg k) (apply M v)
    b′ = norm2 (apply (pow k) (apply M v))

  contract : ∀ k → (∀ v → norm2 (apply (pow k) v) ≤ μ ^ k * norm2 v) →
    ∀ v → form (avg k) (apply M v) ≤ μ * form (avg k) v
  contract k hyp v = +-cancelʳ-≤ (μ ^ k * norm2 v)
    (subst (_≤ μ * form (avg k) v + μ ^ k * norm2 v) (telescope k v) (+-monoʳ-≤ (μ * form (avg k) v) (hyp v)))

  pow-pos : ∀ k → 0# < μ ^ k
  pow-pos zero = 0<1
  pow-pos (suc k) = *-pos μ>0 (pow-pos k)

  ----------------------------------------------------------------------
  -- The main theorem.

  -- Hypothesis: ‖M^(L+1) v‖² ≤ μ^(L+1) ‖v‖² for all v.
  trace-square-bound : ∀ L → (∀ v → norm2 (apply (pow (suc L)) v) ≤ μ ^ suc L * norm2 v) →
    tr M * tr M ≤ sum {n} (λ _ → 1#) * (sum {n} (λ _ → 1#) * μ)
  trace-square-bound L hyp = ≤-trans cs₂ (≤-trans (≤-reflexive (cong (_* norm2 N) (norm2-one))) bound)
    where
    G = avg (suc L)
    S = signed G (avg-sym (suc L))
    open Signed S renaming (M to B; L to C)
    module GF = MatrixForm G (avg-sym (suc L))

    G-cs : ∀ x y → bil G x y * bil G x y ≤ form G x * form G y
    G-cs = GF.Positive.psd-cauchy-schwarz (avg-psd (suc L))

    d-form : ∀ i → form G (B i) ≡ d i
    d-form i = trans (diagonalises S i i) (trans (cong (_* d i) (I-diag i)) (*-identityˡ (d i)))

    coord-B : ∀ i j → coord C (B i) j ≡ I i j
    coord-B i j = left-inverse i j

    norm2-B-pos : ∀ i → 0# < norm2 (B i)
    norm2-B-pos i le = 0<1 (≤-trans (≤-reflexive (sym one²)) (≤-trans cs (≤-reflexive zero-rhs)))
      where
      w : Vec n
      w r = C r i
      one² : dot (B i) w * dot (B i) w ≡ 1#
      one² = trans (cong (λ t → t * t) (trans (coord-B i i) (I-diag i))) (*-identityˡ 1#)
      cs = dot-cauchy-schwarz (B i) w
      zero-rhs : norm2 (B i) * norm2 w ≡ 0#
      zero-rhs = trans (cong (_* norm2 w) (≤-antisym le (norm2-nonneg (B i)))) (zeroˡ _)

    d-pos : ∀ i → 0# < d i
    d-pos i = <-≤-trans (*-pos (pow-pos L) (norm2-B-pos i)) (≤-trans (avg-lower L (B i)) (≤-reflexive (d-form i)))

    -- Nᵢ, the diagonal of M in the basis B.
    N : Vec n
    N i = coord C (apply M (B i)) i

    bil-N : ∀ i → bil G (apply M (B i)) (B i) ≡ N i * d i
    bil-N i = begin
      bil G u (B i)                                            ≡⟨ diagonal-bil {n} {n} {G} {C} {d} factors u (B i) ⟩
      sum (λ j → coord C u j * (d j * coord C (B i) j))        ≡⟨ sum-cong-≋ {n} (λ j → trans (cong (λ t → coord C u j * (d j * t)) (coord-B i j)) (swap (coord C u j) (d j) (I i j))) ⟩
      sum (λ j → I i j * (coord C u j * d j))                  ≡⟨ delta-left i (λ j → coord C u j * d j) ⟩
      N i * d i                                                ∎
      where
      open ≡-Reasoning
      u = apply M (B i)
      swap : ∀ a b c → a * (b * c) ≡ c * (a * b)
      swap a b c = solve 3 (λ a b c → a :* (b :* c) := c :* (a :* b)) refl a b c

    N²≤μ : ∀ i → N i * N i ≤ μ
    N²≤μ i = diff-nonneg⇒≤ (cancel-nonneg (*-pos (d-pos i) (d-pos i)) (subst (0# ≤_) rearrange (≤⇒diff-nonneg chain)))
      where
      u = apply M (B i)
      rearrange : (μ * d i) * d i - (N i * d i) * (N i * d i) ≡ d i * d i * (μ - N i * N i)
      rearrange = solve 3 (λ m D x → (m :* D) :* D :- (x :* D) :* (x :* D) := D :* D :* (m :- x :* x)) refl μ (d i) (N i)
      Gu≤ : form G u ≤ μ * d i
      Gu≤ = subst (form G u ≤_) (cong (μ *_) (d-form i)) (contract (suc L) hyp (B i))
      chain : (N i * d i) * (N i * d i) ≤ (μ * d i) * d i
      chain = ≤-trans (subst₂ _≤_ (cong₂ _*_ (bil-N i) (bil-N i)) (cong (form G u *_) (d-form i)) (G-cs u (B i)))
        (subst₂ _≤_ (*-comm (d i) _) (*-comm (d i) _) (*-mono-nonneg (<⇒≤ (d-pos i)) Gu≤))

    -- Σ Nᵢ = tr (Cᵀ · (M · Bᵀ)) = tr (M · (Bᵀ · Cᵀ)) = tr M.
    BC : (B ᵀ) · (C ᵀ) ≋ I
    BC r s = trans (sum-cong-≋ {n} (λ i → *-comm (B i r) (C s i))) (trans (right-inverse s r) (I-sym s r))

    trace-N : sum N ≡ tr M
    trace-N = begin
      sum N                         ≡⟨ sum-cong-≋ {n} (λ i → sum-cong-≋ {n} (λ r → *-comm (apply M (B i) r) (C r i))) ⟩
      tr ((C ᵀ) · (M · (B ᵀ)))      ≡⟨ tr-cyclic (C ᵀ) (M · (B ᵀ)) ⟩
      tr ((M · (B ᵀ)) · (C ᵀ))      ≡⟨ tr-cong (·-assoc M (B ᵀ) (C ᵀ)) ⟩
      tr (M · ((B ᵀ) · (C ᵀ)))      ≡⟨ tr-cong (·-cong (≋-refl {A = M}) BC) ⟩
      tr (M · I)                    ≡⟨ tr-cong (·-identityʳ M) ⟩
      tr M                          ∎
      where open ≡-Reasoning

    one : Vec n
    one _ = 1#

    cs₂ : tr M * tr M ≤ norm2 one * norm2 N
    cs₂ = subst (_≤ norm2 one * norm2 N) (cong (λ t → t * t) (trans (sum-cong-≋ {n} (λ i → *-identityˡ (N i))) trace-N))
      (dot-cauchy-schwarz one N)

    norm2-one : norm2 one ≡ sum {n} (λ _ → 1#)
    norm2-one = sum-cong-≋ {n} (λ _ → *-identityˡ 1#)

    bound : sum {n} (λ _ → 1#) * norm2 N ≤ sum {n} (λ _ → 1#) * (sum {n} (λ _ → 1#) * μ)
    bound = *-mono-nonneg (sum-nonneg {n} (λ _ → 1#) (λ _ → 0≤1))
      (≤-trans (sum-mono N²≤μ) (≤-reflexive (trans (sum-cong-≋ {n} (λ _ → sym (*-identityˡ μ))) (sym (*-distribʳ-sum {n} μ (λ _ → 1#))))))
