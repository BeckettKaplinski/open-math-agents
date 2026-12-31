import OMAReductions.R_arxiv_2607_27500_c2_R1

theorem OMA.solution : OMA.R_arxiv_2607_27500_c2_R1.H2 := by
  unfold OMA.R_arxiv_2607_27500_c2_R1.H2
  intro G _ _ hEmpty _
  exfalso
  exact hEmpty ⟨1⟩
