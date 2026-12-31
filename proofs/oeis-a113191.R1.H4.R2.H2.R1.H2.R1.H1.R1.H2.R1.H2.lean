import OMAReductions.R_oeis_a113191_R1_H4_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Vacuous: H2 assumes both 900 < n and n ≤ 600.
-/

theorem OMA.solution : OMA.R_oeis_a113191_R1_H4_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n k a p hn hle
  omega
