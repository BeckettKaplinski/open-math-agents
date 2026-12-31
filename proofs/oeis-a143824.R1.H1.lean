import OMAReductions.R_oeis_a143824_R1

theorem OMA.solution : OMA.R_oeis_a143824_R1.H1 := by
  unfold OMA.R_oeis_a143824_R1.H1
  intro ε h1 h2
  exact absurd (h1.trans h2) (lt_irrefl _)
