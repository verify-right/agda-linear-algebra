{-# OPTIONS --safe --without-K #-}
-- Every idempotent matrix over ℤ splits through a free module of finite rank:
-- if E · E = E there are r, i : n × r and p : r × n with p · i = I and i · p = E.
-- See `Matrix.SplitIdempotentSmith` for the argument; here U · E · V = D is conjugated back to E.
-- With M = V⁻¹ U⁻¹, idempotence gives D · M · D = D, and the splitting of D along M is transported by
-- i = U⁻¹ J, p = K V⁻¹.
module Matrix.IdempotentSplittingInteger where

open import Data.Nat.Base using (ℕ)
open import Data.Integer.Base using (ℤ)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (∃; _×_; _,_)
open import Algebra.Bundles using (CommutativeRing)
open import Integer.Smith using (Result; smith; D; equivalent; normal)
open import Matrix.Equivalence ZP.+-*-commutativeRing using (inverse; left; right; left-factor; right-factor; left-invertible; right-invertible; certificate)
private R = CommutativeRing.semiring ZP.+-*-commutativeRing
open import Matrix.Base R
open import Matrix.SplitIdempotentSmith using (Split; split-smith; module Reas; cong-ˡ; cong-ʳ)
open Reas

split-from-smith : ∀ {n} (E : Matrix n n) → E · E ≋ E → Result E →
  ∃ λ r → ∃ λ (i : Matrix n r) → ∃ λ (p : Matrix r n) → (p · i ≋ I) × (i · p ≋ E)
split-from-smith {n} E EE res = go (left-factor eq) (right-factor eq) (inverse (left-invertible eq)) (inverse (right-invertible eq))
        (left (left-invertible eq)) (right (right-invertible eq)) (certificate eq)
        (split-smith (normal res)) 
  where
  eq = equivalent res
  go : ∀ (U V Ui Vi : Matrix n n) → Ui · U ≋ I → V · Vi ≋ I → U · E · V ≋ D res →
    (∀ M → D res · M · D res ≋ D res → Split (D res) M) →
    ∃ λ r → ∃ λ (i : Matrix n r) → ∃ λ (p : Matrix r n) → (p · i ≋ I) × (i · p ≋ E)
  go U V Ui Vi UiU VVi cert S = finish (S (Vi · Ui) hD)
    where
    DM : D res · (Vi · Ui) ≋ (U · E) · Ui
    DM = begin
      D res · (Vi · Ui)        ≈⟨ cong-ˡ (Vi · Ui) (≋-sym cert) ⟩
      ((U · E) · V) · (Vi · Ui) ≈⟨ ·-assoc (U · E) V (Vi · Ui) ⟩
      (U · E) · (V · (Vi · Ui)) ≈⟨ cong-ʳ (U · E) (≋-sym (·-assoc V Vi Ui)) ⟩
      (U · E) · ((V · Vi) · Ui) ≈⟨ cong-ʳ (U · E) (cong-ˡ Ui VVi) ⟩
      (U · E) · (I · Ui)        ≈⟨ cong-ʳ (U · E) (·-identityˡ Ui) ⟩
      (U · E) · Ui              ∎

    UiUEV : Ui · ((U · E) · V) ≋ E · V
    UiUEV = begin
      Ui · ((U · E) · V)  ≈⟨ ≋-sym (·-assoc Ui (U · E) V) ⟩
      (Ui · (U · E)) · V  ≈⟨ cong-ˡ V (≋-sym (·-assoc Ui U E)) ⟩
      ((Ui · U) · E) · V  ≈⟨ cong-ˡ V (cong-ˡ E UiU) ⟩
      (I · E) · V         ≈⟨ cong-ˡ V (·-identityˡ E) ⟩
      E · V               ∎

    hD : D res · (Vi · Ui) · D res ≋ D res
    hD = begin
      (D res · (Vi · Ui)) · D res          ≈⟨ cong-ˡ (D res) DM ⟩
      ((U · E) · Ui) · D res               ≈⟨ cong-ʳ ((U · E) · Ui) (≋-sym cert) ⟩
      ((U · E) · Ui) · ((U · E) · V)       ≈⟨ ·-assoc (U · E) Ui ((U · E) · V) ⟩
      (U · E) · (Ui · ((U · E) · V))       ≈⟨ cong-ʳ (U · E) UiUEV ⟩
      (U · E) · (E · V)                    ≈⟨ ≋-sym (·-assoc (U · E) E V) ⟩
      ((U · E) · E) · V                    ≈⟨ cong-ˡ V (·-assoc U E E) ⟩
      (U · (E · E)) · V                    ≈⟨ cong-ˡ V (cong-ʳ U EE) ⟩
      (U · E) · V                          ≈⟨ cert ⟩
      D res                                ∎

    finish : Split (D res) (Vi · Ui) →
      ∃ λ r → ∃ λ (i : Matrix n r) → ∃ λ (p : Matrix r n) → (p · i ≋ I) × (i · p ≋ E)
    finish (r , J , K , JK , KMJ) = r , Ui · J , K · Vi , pi , ip
      where
      pi : (K · Vi) · (Ui · J) ≋ I
      pi = begin
        (K · Vi) · (Ui · J)     ≈⟨ ·-assoc K Vi (Ui · J) ⟩
        K · (Vi · (Ui · J))     ≈⟨ cong-ʳ K (≋-sym (·-assoc Vi Ui J)) ⟩
        K · ((Vi · Ui) · J)     ≈⟨ ≋-sym (·-assoc K (Vi · Ui) J) ⟩
        (K · (Vi · Ui)) · J     ≈⟨ KMJ ⟩
        I                       ∎

      ip : (Ui · J) · (K · Vi) ≋ E
      ip = begin
        (Ui · J) · (K · Vi)             ≈⟨ ·-assoc Ui J (K · Vi) ⟩
        Ui · (J · (K · Vi))             ≈⟨ cong-ʳ Ui (≋-sym (·-assoc J K Vi)) ⟩
        Ui · ((J · K) · Vi)             ≈⟨ cong-ʳ Ui (cong-ˡ Vi JK) ⟩
        Ui · (D res · Vi)               ≈⟨ cong-ʳ Ui (cong-ˡ Vi (≋-sym cert)) ⟩
        Ui · (((U · E) · V) · Vi)       ≈⟨ cong-ʳ Ui (·-assoc (U · E) V Vi) ⟩
        Ui · ((U · E) · (V · Vi))       ≈⟨ cong-ʳ Ui (cong-ʳ (U · E) VVi) ⟩
        Ui · ((U · E) · I)              ≈⟨ cong-ʳ Ui (·-identityʳ (U · E)) ⟩
        Ui · (U · E)                    ≈⟨ ≋-sym (·-assoc Ui U E) ⟩
        (Ui · U) · E                    ≈⟨ cong-ˡ E UiU ⟩
        I · E                           ≈⟨ ·-identityˡ E ⟩
        E                               ∎

-- Every idempotent integer matrix is a split idempotent through ℤʳ.
idempotent-splits : ∀ {n} (E : Matrix n n) → E · E ≋ E →
  ∃ λ r → ∃ λ (i : Matrix n r) → ∃ λ (p : Matrix r n) → (p · i ≋ I) × (i · p ≋ E)
idempotent-splits E EE = split-from-smith E EE (smith E)
