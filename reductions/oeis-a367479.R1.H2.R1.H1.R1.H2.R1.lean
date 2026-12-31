import OMAReductions.R_oeis_a367479_R1_H2_R1_H1_R1

/-!
Refine H2 at K = 300.
-/

namespace OMA.R_oeis_a367479_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a367479

def H1 : Prop :=
  ∀ K p : ℕ, 150 < K → K ≤ 300 → K ≤ 300 → p ≤ 4 ^ (K + 1) → p.Prime → ∃ r : ℕ, step^[r] p = 2

def H2 : Prop :=
  ∀ K p : ℕ, 300 < K → K ≤ 300 → p ≤ 4 ^ (K + 1) → p.Prime → ∃ r : ℕ, step^[r] p = 2

theorem main : H1 → H2 → OMA.R_oeis_a367479_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 K p hlo
  by_cases h : K ≤ 300
  · exact h1 K p hlo h
  · exact h2 K p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a367479_R1_H2_R1_H1_R1_H2_R1
