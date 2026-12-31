import OMAReductions.R_mo_368866_R3_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 band (300, 450] at z = 375.
-/

namespace OMA.R_mo_368866_R3_H1_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ z p x b : ℕ, 300 < z → z ≤ 375 → 21 < z → p.Prime → z < p → 0 < b →
    x ^ 2 + (p * b) ^ 3 ≠ z.factorial

def H2 : Prop :=
  ∀ z p x b : ℕ, 375 < z → z ≤ 450 → 21 < z → p.Prime → z < p → 0 < b →
    x ^ 2 + (p * b) ^ 3 ≠ z.factorial

theorem main : H1 → H2 → OMA.R_mo_368866_R3_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 z p x b hlo hhi
  by_cases h : z ≤ 375
  · exact h1 z p x b hlo h
  · exact h2 z p x b (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_368866_R3_H1_R1_H2_R1_H1_R1_H1_R1
