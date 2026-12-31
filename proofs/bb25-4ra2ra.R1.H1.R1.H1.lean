import OMAReductions.R_bb25_4ra2ra_R1_H1_R1

/-! Register the sweep simulation from the merged reduction in #421699. -/

theorem OMA.solution : OMA.R_bb25_4ra2ra_R1_H1_R1.H1 := by
  exact OMA.R_bb25_4ra2ra_R1_H1_R1.sweep
