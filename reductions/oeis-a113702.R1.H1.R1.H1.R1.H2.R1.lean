import OMAReductions.R_oeis_a113702_R1_H1_R1_H1_R1

/-!
Refine H2 at p = 5010.
-/

namespace OMA.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a113702

def H1 : Prop :=
  ∀ p : ℕ, 2505 < p → p ≤ 5010 → p ≤ 5003 → p ≤ 10000 → traj p ≠ 10

def H2 : Prop :=
  ∀ p : ℕ, 5010 < p → p ≤ 5003 → p ≤ 10000 → traj p ≠ 10

theorem main : H1 → H2 → OMA.R_oeis_a113702_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 5010
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a113702_R1_H1_R1_H1_R1_H2_R1
