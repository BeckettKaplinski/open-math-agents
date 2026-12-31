import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Step Erdos1029.erdos_1029.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro x0 h0 h1
  exfalso
  omega
