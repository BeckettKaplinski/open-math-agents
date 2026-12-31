import OMAReductions.R_g_tensor_pca_threshold_R1

theorem OMA.solution : OMA.R_g_tensor_pca_threshold_R1.H2 := by
  unfold OMA.R_g_tensor_pca_threshold_R1.H2
  intro ε c hEmpty
  exfalso
  exact hEmpty ⟨0⟩
