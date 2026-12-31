import OMAReductions.R_mse_2751881_R3_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at t = 900.
-/

namespace OMA.R_mse_2751881_R3_H2_R1_H2_R1_H2_R1_H1_R1

open Polynomial AdjoinRoot
open Polynomial
open Filter

def H1 : Prop :=
  ∀ t : ℕ, 600 < t → t ≤ 900 → (t%9=2 ∨ t%9=7) → t%2=1 →
    ∃ q d P : ℕ, q.Prime ∧ t^2*q^6=8*t^2-1+54*P ∧
      ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
      (IsSquare (P:ZMod q) ∧ (P:ZMod q)≠0) ∧
      (∀ p ∈ d.primeFactors, ¬ (q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im) ∧
      (∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P))

def H2 : Prop :=
  ∀ t : ℕ, 900 < t → t ≤ 1200 → (t%9=2 ∨ t%9=7) → t%2=1 →
    ∃ q d P : ℕ, q.Prime ∧ t^2*q^6=8*t^2-1+54*P ∧
      ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
      (IsSquare (P:ZMod q) ∧ (P:ZMod q)≠0) ∧
      (∀ p ∈ d.primeFactors, ¬ (q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im) ∧
      (∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P))

theorem main : H1 → H2 → OMA.R_mse_2751881_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 t hlo hhi
  by_cases h : t ≤ 900
  · exact h1 t hlo h
  · exact h2 t (Nat.lt_of_not_ge h) hhi

end OMA.R_mse_2751881_R3_H2_R1_H2_R1_H2_R1_H1_R1
