import OMAReductions.R_oeis_a082991_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at L = 300.
-/

namespace OMA.R_oeis_a082991_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a082991

def H1 : Prop :=
  ∀ L : ℕ, 150 < L → L ≤ 300 → L ≤ 300 → ∃ x : ℕ, 1 < x ∧ Function.minimalPeriod (fun y => (ArithmeticFunction.sigma 1 y).totient) x = L

def H2 : Prop :=
  ∀ L : ℕ, 300 < L → L ≤ 300 → ∃ x : ℕ, 1 < x ∧ Function.minimalPeriod (fun y => (ArithmeticFunction.sigma 1 y).totient) x = L

theorem main : H1 → H2 → OMA.R_oeis_a082991_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 L hlo
  by_cases h : L ≤ 300
  · exact h1 L hlo h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_oeis_a082991_R1_H2_R1_H2_R1_H1_R1_H2_R1
