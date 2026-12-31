import OMAReductions.R_oeis_a398149_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a398149.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a398149.R1.H1.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ m : ℕ, 304 < m → m ≤ 302 → ...

/-- The bounds 304 < m and m ≤ 302 contradict each other; the implication is vacuous. -/
theorem OMA.solution : OMA.R_oeis_a398149_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro m hm hle
  omega
