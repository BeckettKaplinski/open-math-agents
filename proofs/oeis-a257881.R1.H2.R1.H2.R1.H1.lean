import OMAReductions.R_oeis_a257881_R1_H2_R1_H2_R1

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/423327
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a257881.R1.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_oeis_a257881_R1_H2_R1_H2_R1.H1 := by
  exact OMA.R_oeis_a257881_R1_H2_R1_H2_R1.large_seed
