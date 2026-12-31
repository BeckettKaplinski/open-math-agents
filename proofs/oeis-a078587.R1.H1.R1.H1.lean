import OMAReductions.R_oeis_a078587_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a078587_R1_H1_R1.H1 := by
  intro n _ hn
  subst n
  exact ⟨3, 5, by decide, by decide, rfl⟩
