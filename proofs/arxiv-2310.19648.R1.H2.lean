import OMAReductions.R_arxiv_2310_19648_R1

theorem OMA.solution : OMA.R_arxiv_2310_19648_R1.H2 := by
  unfold OMA.R_arxiv_2310_19648_R1.H2
  intro J K hEmpty
  exfalso
  exact hEmpty ⟨J⟩
