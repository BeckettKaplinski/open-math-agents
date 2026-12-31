import OMAReductions.R_kaneko_zagier_comparison_isomorphism_positive_characteristic_R1

theorem OMA.solution : OMA.R_kaneko_zagier_comparison_isomorphism_positive_characteristic_R1.H2 := by
  unfold OMA.R_kaneko_zagier_comparison_isomorphism_positive_characteristic_R1.H2
  intro F _ _ hEmpty
  exfalso
  exact hEmpty ⟨0⟩
