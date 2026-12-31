import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H2_R1_H1_R1_H2_R1

-- Step Erdos935.erdos_935.parts.iii.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 x1 x2 x3 x4 h0 h1
  exfalso
  omega
