import OMAReductions.R_oeis_a332084_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a332084.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a332084.R1.H1.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ b : ℕ, 304 < b → b ≤ 302 → ...

/-- The bounds 304 < b and b ≤ 302 contradict each other; the implication is vacuous. -/
theorem OMA.solution : OMA.R_oeis_a332084_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro b hb hle
  omega
