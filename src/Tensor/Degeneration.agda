{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeSemiring)
import Tensor.Coefficients
module Tensor.Degeneration {c ℓ} (R P : CommutativeSemiring c ℓ)
  (L : Tensor.Coefficients.Laws R P) where

open CommutativeSemiring R hiding (zero)
private module S = CommutativeSemiring P
open import Tensor.Finite R
open import Tensor.Restriction R using (Restricts; restricts)
import Tensor.Finite P as F
import Tensor.Decomposition P as D
import Tensor.Decomposition R as E
open Tensor.Coefficients.Laws L
open Tensor.Coefficients.Leading R P L
open import Data.Nat.Base as N using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Unit.Base using (tt)
open import Level using (_⊔_)

record Approx {ds} (T : Tensor ds) (h r : ℕ) : Set (c ⊔ ℓ) where
  constructor approx
  field
    terms : Fin r → D.Pure ds
    sound : ∀ x → Lead h (D.eval terms x) (T x)

private
  liftMaps : ∀ {ds es} → Maps es ds → F.Maps es ds
  liftMaps [] = F.[]
  liftMaps (A ∷ As) = (λ j i → C (A j i)) F.∷ liftMaps As

  action : ∀ {ds es h} (As : Maps es ds) (U : F.Tensor ds) (T : Tensor ds) →
    (∀ i → Lead h (U i) (T i)) → ∀ j → Lead h (F.act (liftMaps As) U j) (act As T j)
  action [] U T e tt = e tt
  action (A ∷ As) U T e (j , js) = total
    (λ i → C (A j i) S.* F.act (liftMaps As) (F.tail-at U i) js)
    (λ i → A j i * act As (tail-at T i) js)
    (λ i → scale (A j i) (action As (F.tail-at U i) (tail-at T i) (λ is → e (i , is)) js))

restrict : ∀ {ds es h r} {T : Tensor ds} {U : Tensor es} →
  Restricts T U → Approx T h r → Approx U h r
restrict {T = T} (restricts As eq) (approx f e) =
  approx (λ i → D.transform (liftMaps As) (f i)) λ j →
    change (D.act-law (liftMaps As) f j) (eq j) (action As (D.eval f) T e j)

plus-same : ∀ {ds h r s} {T U : Tensor ds} →
  Approx T h r → Approx U h s → Approx (λ x → T x + U x) h (r N.+ s)
plus-same (approx f e) (approx g d) = approx (D.append f g) λ x →
  change (D.append-law f g x) refl (add (e x) (d x))

private
  shiftTerm : ∀ {d ds} → D.Pure (d ∷ ds) → D.Pure (d ∷ ds)
  shiftTerm (u D.∷ us) = (λ i → X S.* u i) D.∷ us

  shift-law : ∀ {d ds} (u : D.Pure (d ∷ ds)) x →
    D.value (shiftTerm u) x S.≈ X S.* D.value u x
  shift-law (u D.∷ us) (i , is) = S.*-assoc _ _ _

delay : ∀ {d ds h r} {T : Tensor (d ∷ ds)} → Approx T h r → Approx T (suc h) r
delay (approx f e) = approx (λ i → shiftTerm (f i)) λ x →
  change (S.trans (F.sum-cong-≋ (λ i → shift-law (f i) x))
    (S.sym (F.*-distribˡ-sum X (λ i → D.value (f i) x)))) refl (raise (e x))

private
  liftPure : ∀ {ds} → E.Pure ds → D.Pure ds
  liftPure E.[] = D.[]
  liftPure (u E.∷ us) = (λ i → C (u i)) D.∷ liftPure us

  lift-law : ∀ {ds} (u : E.Pure ds) x → Lead 0 (D.value (liftPure u) x) (E.value u x)
  lift-law E.[] tt = (λ i ()) , unit
  lift-law (u E.∷ us) (i , is) = scale (u i) (lift-law us is)

embed : ∀ {ds r} {T : Tensor ds} → E.Exact T r → Approx T 0 r
embed (E.exact f e) = approx (λ i → liftPure (f i)) λ x →
  change S.refl (e x) (total (λ i → D.value (liftPure (f i)) x)
    (λ i → E.value (f i) x) (λ i → lift-law (f i) x))
