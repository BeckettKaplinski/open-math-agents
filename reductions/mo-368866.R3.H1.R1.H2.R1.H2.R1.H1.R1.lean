import OMAReductions.R_mo_368866_R3_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (600, 1200] at z = 900.
-/

namespace OMA.R_mo_368866_R3_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ z p x b : ℕ, 600 < z → z ≤ 900 → 21 < z → p.Prime → z < p → 0 < b →
    x ^ 2 + (p * b) ^ 3 ≠ z.factorial

def H2 : Prop :=
  ∀ z p x b : ℕ, 900 < z → z ≤ 1200 → 21 < z → p.Prime → z < p → 0 < b →
    x ^ 2 + (p * b) ^ 3 ≠ z.factorial

theorem main : H1 → H2 → OMA.R_mo_368866_R3_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 z p x b hlo hhi
  by_cases h : z ≤ 900
  · exact h1 z p x b hlo h
  · exact h2 z p x b (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_368866_R3_H1_R1_H2_R1_H2_R1_H1_R1
