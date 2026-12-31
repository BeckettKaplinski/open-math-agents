import OMAReductions.R_Erdos583_erdos_583_R3_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1

-- Step Erdos583.erdos_583.R3.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos583.erdos_583.R3.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ n : ℕ, 300 < n → n ≤ 300 → 6 < n → ...

/-- The bounds 300 < n and n ≤ 300 contradict each other; the implication is vacuous. -/
theorem OMA.solution : OMA.R_Erdos583_erdos_583_R3_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n h1 h2
  omega
