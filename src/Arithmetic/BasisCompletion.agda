{-# OPTIONS --safe --without-K #-}
-- Completion of an independent list to a basis of K^d over a field with decidable equality.
--
-- Setting as in `Arithmetic.RankSeparation`: vectors are functions Fin d → K, `Comb cs v` says that v is a linear
-- combination of the list cs, and `dot φ v = Σₓ v(x)·φ(x)`.
--
-- Results (all constructive).
--   * `kernel-vector`: a system of fewer than k homogeneous linear equations in k unknowns has a solution with a
--     nonzero entry. Proof: induction on k. If every equation has coefficient 0 at the first unknown, e₀ is a solution.
--     Otherwise take an equation p with p₀ ≠ 0, eliminate the first unknown from the other equations, solve the
--     remaining system in k − 1 unknowns and solve for the first unknown from p.
--   * `Indep cs`: each member lies outside the span of the members after it (the form produced by a greedy flush).
--   * `independent-≤`: an independent list in K^d has length ≤ d. A dependence among more than d columns is a
--     nonzero kernel vector of the d × length rows (`kernel-vector`); the first nonzero coefficient contradicts `Indep`.
--   * `independent-spans` (b): d independent vectors span K^d.
--   * `outside-coordinate` (a): fewer than d vectors miss some coordinate vector, so some coordinate functional is
--     nonzero on a vector outside their span.
--   * `complete-basis`: an independent list of length ≤ d extends by coordinate vectors to an independent list of length d.
-- Elimination as in Horn–Johnson, Matrix Analysis, 2nd ed., §0.7 (recalled, not re-verified). The statements are the
-- standard dimension bounds for finite-dimensional vector spaces (Axler, Linear Algebra Done Right, 3rd ed., 2.23, 2.39).
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.BasisCompletion {ℓ} (R : CommutativeRing 0ℓ ℓ)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#)
  (1≢0 : ¬ (K.1# K.≈ K.0#)) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _<_; _≤_; s≤s; z≤n; s<s⁻¹)
open import Data.Nat.Properties using (<-≤-connex; ≤-refl; <⇒≤; +-suc; ≤-reflexive; <-irrefl; 1+n≰n; m≤m+n; m+[n∸m]≡n)
open import Data.Fin.Base using (Fin; suc; toℕ)
import Data.Fin.Base as Fin
import Data.List.Base
open import Data.List.Base using (List; []; _∷_; length; lookup; tabulate)
import Data.List.Properties
import Data.Nat.Properties as ℕP
import Data.Nat.Base as ℕ
import Data.List.Relation.Unary.All.Properties as AllP
open import Data.Fin.Base using (Fin)
open import Data.List.Properties using (length-tabulate)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
import Relation.Binary.PropositionalEquality as ≡
open ≡ using (_≡_)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -‿distribʳ-*)
open import Arithmetic.RankSeparation R _≟_ inv
open import Matrix.Base semiring using (sum; sum-cong-≋; sum-zero; I)
import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid as CMSum

private
  tl : ∀ {n} → Vec (suc n) → Vec n
  tl v x = v (suc x)

  dot-sym : ∀ {d} (φ v : Vec d) → dot φ v ≈ dot v φ
  dot-sym {d} φ v = sum-cong-≋ {d} (λ x → *-comm (v x) (φ x))

  hd : ∀ {n} → Vec (suc n) → Carrier
  hd v = v Fin.zero

  dot-suc : ∀ {n} (φ v : Vec (suc n)) → dot φ v ≈ hd v * hd φ + dot (tl φ) (tl v)
  dot-suc φ v = refl

  -- Split a list at the first member that violates P.
  split : ∀ {n} {P : Vec n → Set ℓ} → (∀ r → Dec (P r)) → (xs : List (Vec n)) →
    All P xs ⊎ Σ (Vec n) λ p → Σ (List (Vec n)) λ ys → ¬ P p × (length xs ≡ suc (length ys)) ×
      (∀ {Q : Vec n → Set ℓ} → Q p → All Q ys → All Q xs)
  split P? [] = inj₁ []
  split P? (x ∷ xs) with P? x
  ... | no ¬px = inj₂ (x , xs , ¬px , ≡.refl , λ qx qs → qx ∷ qs)
  ... | yes px with split P? xs
  ...   | inj₁ ps = inj₁ (px ∷ ps)
  ...   | inj₂ (p , ys , ¬pp , eq , f) = inj₂ (p , x ∷ ys , ¬pp , ≡.cong suc eq , λ { qp (qx ∷ qs) → qx ∷ f qp qs })

  -- Arithmetic of the elimination step.
  pivot-eq : ∀ {p δ T} → p * δ ≈ 1# → p * (- (δ * T)) + T ≈ 0#
  pivot-eq {p} {δ} {T} e = begin
    p * (- (δ * T)) + T ≈⟨ +-cong (sym (-‿distribʳ-* p (δ * T))) refl ⟩
    - (p * (δ * T)) + T ≈⟨ +-cong (-‿cong (sym (*-assoc p δ T))) refl ⟩
    - ((p * δ) * T) + T ≈⟨ +-cong (-‿cong (*-cong e refl)) refl ⟩
    - (1# * T) + T ≈⟨ +-cong (-‿cong (*-identityˡ T)) refl ⟩
    - T + T ≈⟨ -‿inverseˡ T ⟩
    0# ∎

  row-eq : ∀ {r δ T D} → D + (- (r * δ)) * T ≈ 0# → r * (- (δ * T)) + D ≈ 0#
  row-eq {r} {δ} {T} {D} e = begin
    r * (- (δ * T)) + D ≈⟨ +-comm _ _ ⟩
    D + r * (- (δ * T)) ≈⟨ +-cong refl (trans (sym (-‿distribʳ-* r (δ * T))) (trans (-‿cong (sym (*-assoc r δ T))) (-‿distribˡ-* (r * δ) T))) ⟩
    D + (- (r * δ)) * T ≈⟨ e ⟩
    0# ∎

-- A system of fewer than k equations in k unknowns has a solution with a nonzero entry.
kernel-vector : ∀ k (eqs : List (Vec k)) → length eqs < k →
  Σ (Vec k) λ a → All (λ r → dot a r ≈ 0#) eqs × Σ (Fin k) λ x → ¬ a x ≈ 0#
kernel-vector zero eqs ()
kernel-vector (suc k) eqs lt = go (split (λ r → hd r ≟ 0#) eqs)
  where
    go : All (λ r → hd r ≈ 0#) eqs ⊎ (Σ (Vec (suc k)) λ p → Σ (List (Vec (suc k))) λ ys → ¬ (hd p ≈ 0#) ×
           (length eqs ≡ suc (length ys)) × (∀ {Q : Vec (suc k) → Set ℓ} → Q p → All Q ys → All Q eqs)) →
         Σ (Vec (suc k)) λ a → All (λ r → dot a r ≈ 0#) eqs × Σ (Fin (suc k)) λ x → ¬ a x ≈ 0#
    go (inj₁ z) = I Fin.zero , All.map (λ {r} h → trans (coord r Fin.zero) h) z , Fin.zero , 1≢0
    go (inj₂ (p , ys , ¬p0 , eq , f)) with inv ¬p0
    ... | δ , pδ = a , f killp (All.map (λ {r} h → kill-row r h) (AllP.map⁻ kills)) , suc y , ny
      where
        elim : Vec (suc k) → Vec k
        elim r = tl (ray r (- (hd r * δ)) p)
        lt′ : length (Data.List.Base.map elim ys) < k
        lt′ = ≡.subst (λ m → m < k) (≡.sym (Data.List.Properties.length-map elim ys)) (s<s⁻¹ (≡.subst (λ m → m < suc k) eq lt))
        rec = kernel-vector k (Data.List.Base.map elim ys) lt′
        a′ = proj₁ rec
        kills = proj₁ (proj₂ rec)
        y = proj₁ (proj₂ (proj₂ rec))
        ny = proj₂ (proj₂ (proj₂ rec))
        T = dot a′ (tl p)
        a : Vec (suc k)
        a Fin.zero = - (δ * T)
        a (suc x) = a′ x
        killp : dot a p ≈ 0#
        killp = trans (dot-suc a p) (pivot-eq pδ)
        kill-row : ∀ r → dot a′ (elim r) ≈ 0# → dot a r ≈ 0#
        kill-row r h = trans (dot-suc a r) (row-eq (trans (sym (dot-ray a′ (tl r) (tl p) (- (hd r * δ)))) h))

-- Independence: each member lies outside the span of the members after it.
data Indep {d} : List (Vec d) → Set ℓ where
  [] : Indep []
  _∷_ : ∀ {c cs} → ¬ Comb cs c → Indep cs → Indep (c ∷ cs)

-- The combination Σⱼ aⱼ·csⱼ.
lincomb : ∀ {d} (cs : List (Vec d)) → (Fin (length cs) → Carrier) → Vec d
lincomb [] a x = 0#
lincomb (c ∷ cs) a x = a Fin.zero * c x + lincomb cs (λ j → a (suc j)) x

private
  cancel : ∀ α c L → L ≈ (α * c + L) + (- α) * c
  cancel α c L = begin
    L ≈⟨ sym (+-identityʳ L) ⟩
    L + 0# ≈⟨ +-cong refl (sym (trans (*-cong (-‿inverseʳ α) refl) (zeroˡ c))) ⟩
    L + (α + - α) * c ≈⟨ +-cong refl (distribʳ c α (- α)) ⟩
    L + (α * c + (- α) * c) ≈⟨ sym (+-assoc L (α * c) _) ⟩
    (L + α * c) + (- α) * c ≈⟨ +-cong (+-comm L (α * c)) refl ⟩
    (α * c + L) + (- α) * c ∎

Comb-lin : ∀ {d} (cs : List (Vec d)) a → Comb cs (lincomb cs a)
Comb-lin [] a = nil (λ x → refl)
Comb-lin (c ∷ cs) a = cons (- a Fin.zero) (Comb-cong (λ x → cancel (a Fin.zero) (c x) _) (Comb-lin cs _))

lincomb-scale : ∀ {d} (cs : List (Vec d)) a s (x : Fin d) → lincomb cs (λ j → s * a j) x ≈ s * lincomb cs a x
lincomb-scale [] a s x = sym (zeroʳ s)
lincomb-scale (c ∷ cs) a s x = begin
  (s * a Fin.zero) * c x + lincomb cs _ x ≈⟨ +-cong (*-assoc s _ _) (lincomb-scale cs _ s x) ⟩
  s * (a Fin.zero * c x) + s * lincomb cs _ x ≈⟨ sym (distribˡ s _ _) ⟩
  s * (a Fin.zero * c x + lincomb cs _ x) ∎

-- A dependence among independent vectors is trivial.
dependence : ∀ {d} (cs : List (Vec d)) → Indep cs → ∀ a → (∀ x → lincomb cs a x ≈ 0#) → ∀ j → a j ≈ 0#
dependence [] [] a z ()
dependence (c ∷ cs) (nc ∷ ind) a z = go
  where
    a′ = λ j → a (suc j)
    -- a₀·c + L ≈ 0 gives a₀·c ≈ −L
    head-neg : ∀ x → a Fin.zero * c x ≈ - lincomb cs a′ x
    head-neg x = begin
      a Fin.zero * c x ≈⟨ sym (+-identityʳ _) ⟩
      a Fin.zero * c x + 0# ≈⟨ +-cong refl (sym (-‿inverseʳ (lincomb cs a′ x))) ⟩
      a Fin.zero * c x + (lincomb cs a′ x + - lincomb cs a′ x) ≈⟨ sym (+-assoc _ _ _) ⟩
      (a Fin.zero * c x + lincomb cs a′ x) + - lincomb cs a′ x ≈⟨ +-cong (z x) refl ⟩
      0# + - lincomb cs a′ x ≈⟨ +-identityˡ _ ⟩
      - lincomb cs a′ x ∎
    head-zero : a Fin.zero ≈ 0#
    head-zero with a Fin.zero ≟ 0#
    ... | yes h = h
    ... | no n with inv n
    ...   | δ , aδ = ⊥-elim (nc (Comb-cong (λ x → sym (c-eq x)) (Comb-lin cs (λ j → (- δ) * a′ j))))
      where
        c-eq : ∀ x → c x ≈ lincomb cs (λ j → (- δ) * a′ j) x
        c-eq x = begin
          c x ≈⟨ sym (*-identityˡ _) ⟩
          1# * c x ≈⟨ *-cong (sym (trans (*-comm _ _) aδ)) refl ⟩
          (δ * a Fin.zero) * c x ≈⟨ *-assoc δ _ _ ⟩
          δ * (a Fin.zero * c x) ≈⟨ *-cong refl (head-neg x) ⟩
          δ * (- lincomb cs a′ x) ≈⟨ sym (-‿distribʳ-* δ _) ⟩
          - (δ * lincomb cs a′ x) ≈⟨ -‿distribˡ-* δ _ ⟩
          (- δ) * lincomb cs a′ x ≈⟨ sym (lincomb-scale cs a′ (- δ) x) ⟩
          lincomb cs (λ j → (- δ) * a′ j) x ∎
    tail-zero : ∀ x → lincomb cs a′ x ≈ 0#
    tail-zero x = begin
      lincomb cs a′ x ≈⟨ sym (+-identityˡ _) ⟩
      0# + lincomb cs a′ x ≈⟨ +-cong (sym (trans (*-cong head-zero refl) (zeroˡ _))) refl ⟩
      a Fin.zero * c x + lincomb cs a′ x ≈⟨ z x ⟩
      0# ∎
    go : ∀ j → a j ≈ 0#
    go Fin.zero = head-zero
    go (suc j) = dependence cs ind a′ tail-zero j

private
  lincomb≈dot : ∀ {d} (cs : List (Vec d)) a (x : Fin d) → lincomb cs a x ≈ dot a (λ j → lookup cs j x)
  lincomb≈dot [] a x = refl
  lincomb≈dot (c ∷ cs) a x = trans (+-cong (*-comm _ _) (lincomb≈dot cs _ x)) (sym (dot-suc a (λ j → lookup (c ∷ cs) j x)))

-- An independent list in K^d has at most d members.
independent-≤ : ∀ {d} {cs : List (Vec d)} → Indep cs → length cs ≤ d
independent-≤ {d} {cs} ind with <-≤-connex d (length cs)
... | inj₂ le = le
... | inj₁ d<len = ⊥-elim (ny (dependence cs ind a (λ x → trans (lincomb≈dot cs a x) (AllP.tabulate⁻ kills x)) y))
  where
    k = length cs
    row : Fin d → Vec k
    row x j = lookup cs j x
    eqs = tabulate row
    lt : length eqs < k
    lt = ≡.subst (_< k) (≡.sym (length-tabulate row)) d<len
    rec = kernel-vector k eqs lt
    a = proj₁ rec
    kills = proj₁ (proj₂ rec)
    y = proj₁ (proj₂ (proj₂ rec))
    ny = proj₂ (proj₂ (proj₂ rec))

-- (b) d independent vectors span K^d.
independent-spans : ∀ {d} {cs : List (Vec d)} → Indep cs → length cs ≡ d → ∀ v → Comb cs v
independent-spans {d} {cs} ind eq v with separate cs v
... | inj₁ c = c
... | inj₂ (φ , k , n) = ⊥-elim (1+n≰n (≡.subst (λ m → suc m ≤ d) eq (independent-≤ ((λ cv → n (kills-comb φ k cv)) ∷ ind))))

-- (a) Fewer than d vectors miss some coordinate vector, on which the coordinate functional is nonzero.
outside-coordinate : ∀ {d} (cs : List (Vec d)) → length cs < d → Σ (Fin d) λ x → ¬ Comb cs (I x)
outside-coordinate {d} cs lt with kernel-vector d cs lt
... | a , kills , x , nx = x , λ cb → nx (trans (sym (coord a x)) (trans (dot-sym (I x) a) (kills-comb a kills cb)))

-- An independent list of length d − m extends by m coordinate vectors to d independent vectors.
complete-from : ∀ {d} m (cs : List (Vec d)) → length cs ℕ.+ m ≡ d → Indep cs →
  Σ (List (Vec d)) λ ds → Indep ds × length ds ≡ d
complete-from zero cs eq ind = cs , ind , ≡.trans (≡.sym (ℕP.+-identityʳ (length cs))) eq
complete-from {d} (suc m) cs eq ind with outside-coordinate cs (≡.subst (suc (length cs) ≤_) (≡.trans (≡.sym (+-suc (length cs) m)) eq) (s≤s (m≤m+n (length cs) m)))
... | x , nx = complete-from m (I x ∷ cs) (≡.trans (≡.sym (+-suc (length cs) m)) eq) (nx ∷ ind)

-- Completion to a basis: every independent list extends to d independent vectors, which span.
complete-basis : ∀ {d} {cs : List (Vec d)} → Indep cs →
  Σ (List (Vec d)) λ ds → Indep ds × length ds ≡ d × ∀ v → Comb ds v
complete-basis {d} {cs} ind with complete-from (d ∸ length cs) cs (m+[n∸m]≡n (independent-≤ ind)) ind
... | ds , ind′ , eq = ds , ind′ , eq , independent-spans ind′ eq
