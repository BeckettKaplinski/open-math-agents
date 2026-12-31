import OMAReductions.R_oeis_a372263_R1

theorem OMA.solution : OMA.R_oeis_a372263_R1.H1 := by
  unfold OMA.R_oeis_a372263_R1.H1
  intro l h _ ho
  exact absurd h (by rw [Nat.odd_iff] at ho; omega)
