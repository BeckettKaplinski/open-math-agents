import OMAReductions.R_pv1_sat_solvers_R1

theorem OMA.solution : OMA.R_pv1_sat_solvers_R1.H2 := by
  unfold OMA.R_pv1_sat_solvers_R1.H2
  intro g hEmpty
  exfalso
  exact hEmpty ⟨g⟩
