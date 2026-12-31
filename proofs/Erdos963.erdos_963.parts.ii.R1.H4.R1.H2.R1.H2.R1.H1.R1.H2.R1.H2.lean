import OMAReductions.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos963.erdos_963.parts.ii.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos963.erdos_963.parts.ii.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ d : ℕ, 300 < d → d ≤ 300 → ...

/-- The bounds 300 < d and d ≤ 300 contradict each other; the implication is vacuous. -/
theorem OMA.solution : OMA.R_Erdos963_erdos_963_parts_ii_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro d h1 h2
  omega
