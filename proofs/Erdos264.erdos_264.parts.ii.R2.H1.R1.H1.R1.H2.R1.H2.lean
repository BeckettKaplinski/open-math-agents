import OMAReductions.R_Erdos264_erdos_264_parts_ii_R2_H1_R1_H1_R1_H2_R1

-- Step Erdos264.erdos_264.parts.ii.R2.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos264.erdos_264.parts.ii.R2.H1.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ N0 : ℕ, 300 < N0 → N0 ≤ 300 → ...

/-- The bounds 300 < N0 and N0 ≤ 300 contradict each other; the implication is vacuous. -/
theorem OMA.solution : OMA.R_Erdos264_erdos_264_parts_ii_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro N0 h1 h2
  omega
