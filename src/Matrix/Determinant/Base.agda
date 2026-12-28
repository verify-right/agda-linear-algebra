{-# OPTIONS --safe --without-K #-}
-- The definition of the determinant, and its alternation.
--
-- A matrix is a word of d rows, each a function Fin m → R. For a word of
-- column indices σ ∈ (Fin m)ᵈ, term(A, σ) = ∏ᵢ A_{iσᵢ}, and
--   D(A) = Σ_σ ε(σ)·term(A, σ),        det A = D(rows of A)   (`D`, `det`),
-- summing over all mᵈ words (`box`); ε vanishes on words with a repeated
-- letter (`Matrix.Determinant.Sign`), so only permutations contribute.
--   * `D-alternating`: two equal adjacent rows give 0, exchanging adjacent
--     rows negates;
--   * `weighted-units`: Σ_σ W(σ)·term(A, σ) = W(v) if A has the unit rows
--     e_{v₁}, …, e_{v_d}.
-- Reference: S. Lang, Algebra, revised 3rd ed., Springer GTM 211, 2002,
--   Chapter XIII, §4.
open import Algebra.Bundles using (CommutativeRing)
module Matrix.Determinant.Base {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base as Fin using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; map; tabulate)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.Reasoning.Setoid setoid
open import Algebra.Properties.CommutativeMonoid.Sum +-commutativeMonoid using (sum; sum-cong-≋; sum-replicate-zero; ∑-comm; ∑-distrib-+)
open import Algebra.Properties.Semiring.Sum semiring using (*-distribˡ-sum)
open import Algebra.Alternating R
open import Algebra.WordSum as WordSum using (IsWordSum)
open import Matrix.Determinant.Sign R using (ε; ε-alternating)
open import Matrix.Base semiring using (Matrix; I; delta-left)
open import Ring.IntegerSolver R using (solve; _:=_; _:+_; _:*_; :-_; con)
open import Data.Integer.Base using (+_)

private
  variable m k : ℕ

Row : ℕ → Set c
Row m = Fin m → Carrier

------------------------------------------------------------------------
-- Sums over words

box : ∀ {d} → (Vec (Fin m) d → Carrier) → Carrier
box {d = zero} F = F []
box {d = suc d} F = sum (λ a → box (λ v → F (a ∷ v)))

-- `box` follows the rules of a word sum with letters Fin m, so its laws come from those of `sum`.
box-rules : IsWordSum setoid [] (_∷_ {A = Fin m}) (λ _ → sum) (λ d → box {d = d})
box-rules = record { at-nil = λ F → refl ; at-cons = λ d F → refl }

private module Box {m} = WordSum.Laws setoid (box-rules {m}) (λ _ → sum-cong-≋)

box-cong : ∀ {d} {F G : Vec (Fin m) d → Carrier} → (∀ v → F v ≈ G v) → box F ≈ box G
box-cong {d = d} = Box.cong d

box-scale : ∀ {d} x (F : Vec (Fin m) d → Carrier) → box (λ v → x * F v) ≈ x * box F
box-scale {d = d} x F = sym (Box.image (x *_) *-congˡ (λ _ → *-distribˡ-sum x) d F)

box-add : ∀ {d} (F G : Vec (Fin m) d → Carrier) → box (λ v → F v + G v) ≈ box F + box G
box-add {d = d} = Box.binary _+_ +-cong (λ _ → ∑-distrib-+) d

sum-box : ∀ {d n} (F : Fin n → Vec (Fin m) d → Carrier) → sum (λ a → box (F a)) ≈ box (λ v → sum (λ a → F a v))
sum-box {d = d} F = Box.exchange sum sum-cong-≋ (λ _ G → ∑-comm (λ i a → G a i)) d (λ v i → F i v)

box-swap : ∀ {d e} (F : Vec (Fin m) d → Vec (Fin k) e → Carrier) →
  box (λ σ → box (λ τ → F σ τ)) ≈ box (λ τ → box (λ σ → F σ τ))
box-swap {d = d} {e} F = Box.exchange (box {d = d}) box-cong (λ _ G → sym (sum-box {d = d} G)) e (λ τ σ → F σ τ)

box-vanishes : ∀ {d} (F : Vec (Fin m) d → Carrier) → (∀ v → F v ≈ 0#) → box F ≈ 0#
box-vanishes {m} {d} F = Box.closed (_≈ 0#) trans (λ _ h → trans (sum-cong-≋ h) (sum-replicate-zero m)) d

------------------------------------------------------------------------
-- The determinant

term : ∀ {d} → Vec (Row m) d → Vec (Fin m) d → Carrier
term [] [] = 1#
term (r ∷ rs) (a ∷ σ) = r a * term rs σ

-- D with an arbitrary weight in place of ε.
weighted : ∀ {d} → (Vec (Fin m) d → Carrier) → Vec (Row m) d → Carrier
weighted W rs = box (λ σ → W σ * term rs σ)

D : ∀ {d} → Vec (Row m) d → Carrier
D = weighted ε

det : ∀ {n} → Matrix n n → Carrier
det A = D (tabulate A)

box-const-zero : ∀ {d} → box {m = m} {d = d} (λ _ → 0#) ≈ 0#
box-const-zero {d = d} = box-vanishes {d = d} _ (λ _ → refl)

private
  sum-neg : ∀ {n} (f : Fin n → Carrier) → sum (λ a → - f a) ≈ - sum f
  sum-neg {zero} f = sym (trans (sym (+-identityˡ (- 0#))) (-‿inverseʳ 0#))
  sum-neg {suc n} f = trans (+-congˡ (sum-neg (λ a → f (Fin.suc a)))) (solve 2 (λ x y → :- x :+ :- y := :- (x :+ y)) refl _ _)

  box-neg : ∀ {d} (F : Vec (Fin m) d → Carrier) → box (λ σ → - F σ) ≈ - box F
  box-neg F = trans (box-cong (λ σ → solve 1 (λ x → :- x := (:- con (+ 1)) :* x) refl (F σ)))
    (trans (box-scale (- 1#) F) (solve 1 (λ x → (:- con (+ 1)) :* x := :- x) refl _))

  -- Σ_a Σ_b g(a, b) = 0 if g is antisymmetric with zero diagonal.
  pair-zero : ∀ {n} (g : Fin n → Fin n → Carrier) → (∀ a b → g b a ≈ - g a b) → (∀ a → g a a ≈ 0#) →
    sum (λ a → sum (λ b → g a b)) ≈ 0#
  pair-zero {zero} g anti diag = refl
  pair-zero {suc n} g anti diag = begin
    (g 0F 0F + sum (λ b → g 0F (Fin.suc b))) + sum (λ a → g (Fin.suc a) 0F + sum (λ b → g (Fin.suc a) (Fin.suc b)))
      ≈⟨ +-cong (+-congʳ (diag 0F)) (∑-distrib-+ (λ a → g (Fin.suc a) 0F) (λ a → sum (λ b → g (Fin.suc a) (Fin.suc b)))) ⟩
    (0# + s) + (sum (λ a → g (Fin.suc a) 0F) + rest)
      ≈⟨ +-congˡ (+-congʳ (trans (sum-cong-≋ (λ a → anti 0F (Fin.suc a))) (sum-neg (λ a → g 0F (Fin.suc a))))) ⟩
    (0# + s) + (- s + rest)
      ≈⟨ +-congˡ (+-congˡ (pair-zero (λ a b → g (Fin.suc a) (Fin.suc b)) (λ a b → anti (Fin.suc a) (Fin.suc b)) (λ a → diag (Fin.suc a)))) ⟩
    (0# + s) + (- s + 0#)
      ≈⟨ solve 1 (λ s → (con (+ 0) :+ s) :+ (:- s :+ con (+ 0)) := con (+ 0)) refl s ⟩
    0# ∎
    where
    0F = Fin.zero
    s = sum (λ b → g 0F (Fin.suc b))
    rest = sum (λ a → sum (λ b → g (Fin.suc a) (Fin.suc b)))

-- Expanding the first row.
weighted-first : ∀ {d} (W : Vec (Fin m) (suc d) → Carrier) r (rs : Vec (Row m) d) →
  weighted W (r ∷ rs) ≈ sum (λ a → r a * weighted (λ σ → W (a ∷ σ)) rs)
weighted-first {d = d} W r rs = sum-cong-≋ (λ a → trans (box-cong {d = d} (λ σ → solve 3 (λ w x t → w :* (x :* t) := x :* (w :* t)) refl (W (a ∷ σ)) (r a) (term rs σ)))
  (box-scale (r a) (λ σ → W (a ∷ σ) * term rs σ)))

weighted-alternating : ∀ {d} {W : Vec (Fin m) d → Carrier} → Alternating W → Alternating (weighted {m = m} W)
weighted-alternating {d = zero} _ = tt
weighted-alternating {d = suc zero} {W} (_ , w) = tt , λ _ → tt
weighted-alternating {m = m} {d = suc (suc d)} {W} ((ws , wz) , w) =
  ((λ r s v → swap r s v) , (λ r v → same r v))
  , λ r → alt-cong (λ v → sym (weighted-first W r v)) (alt-sum (λ a v → r a * weighted (λ σ → W (a ∷ σ)) v)
      (λ a → alt-scale (r a) (weighted-alternating (w a))))
  where
  g : Row m → Row m → Vec (Row m) d → Fin m → Fin m → Carrier
  g r s v a b = box (λ σ → W (a ∷ b ∷ σ) * (r a * (s b * term v σ)))
  swap : ∀ r s v → weighted W (r ∷ s ∷ v) ≈ - weighted W (s ∷ r ∷ v)
  swap r s v = begin
    sum (λ a → sum (λ b → g r s v a b))
      ≈⟨ ∑-comm (g r s v) ⟩
    sum (λ b → sum (λ a → g r s v a b))
      ≈⟨ sum-cong-≋ (λ b → sum-cong-≋ (λ a → box-cong (λ σ →
           trans (*-cong (ws a b σ) (solve 3 (λ x y t → x :* (y :* t) := y :* (x :* t)) refl _ _ _))
             (solve 2 (λ w q → (:- w) :* q := :- (w :* q)) refl _ _)))) ⟩
    sum (λ b → sum (λ a → box (λ σ → - (W (b ∷ a ∷ σ) * (s b * (r a * term v σ))))))
      ≈⟨ sum-cong-≋ (λ b → sum-cong-≋ (λ a → box-neg {d = d} (λ σ → W (b ∷ a ∷ σ) * (s b * (r a * term v σ))))) ⟩
    sum (λ b → sum (λ a → - g s r v b a))
      ≈⟨ trans (sum-cong-≋ (λ b → sum-neg (g s r v b))) (sum-neg (λ b → sum (g s r v b))) ⟩
    - sum (λ b → sum (λ a → g s r v b a)) ∎
  same : ∀ r v → weighted W (r ∷ r ∷ v) ≈ 0#
  same r v = pair-zero (g r r v)
    (λ a b → trans (box-cong (λ σ → trans (*-cong (ws b a σ) (solve 3 (λ x y t → y :* (x :* t) := x :* (y :* t)) refl (r a) (r b) _))
                                         (solve 2 (λ w q → (:- w) :* q := :- (w :* q)) refl _ _)))
               (box-neg {d = d} (λ σ → W (a ∷ b ∷ σ) * (r a * (r b * term v σ)))))
    (λ a → trans (box-cong (λ σ → trans (*-congʳ (wz a σ)) (zeroˡ _))) (box-const-zero {d = d}))

D-alternating : ∀ d → Alternating {X = Row m} {d = d} D
D-alternating d = weighted-alternating (ε-alternating d)

-- The rows of A·B from the rows of A.
rows-times : ∀ {d} → Vec (Row k) d → (Fin k → Row m) → Vec (Row m) d
rows-times rs B = map (λ r j → sum (λ l → r l * B l j)) rs

-- The matrix with unit rows e_{v₁}, …, e_{v_d}.
weighted-units : ∀ {d} (W : Vec (Fin m) d → Carrier) (v : Vec (Fin m) d) → weighted W (map I v) ≈ W v
weighted-units W [] = *-identityʳ _
weighted-units W (b ∷ v) = begin
  weighted W (map I (b ∷ v))
    ≈⟨ weighted-first W (I b) (map I v) ⟩
  sum (λ a → I b a * weighted (λ σ → W (a ∷ σ)) (map I v))
    ≈⟨ sum-cong-≋ (λ a → *-congˡ (weighted-units (λ σ → W (a ∷ σ)) v)) ⟩
  sum (λ a → I b a * W (a ∷ v))
    ≈⟨ delta-left b (λ a → W (a ∷ v)) ⟩
  W (b ∷ v) ∎
