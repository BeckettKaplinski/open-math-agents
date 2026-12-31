import OMAReductions.R_oeis_a217016_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a217016.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a217016.R1.H2.R1.H1.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ n : ℕ, 310 < n → n ≤ 305 → ...

/-- The bounds 310 < n and n ≤ 305 contradict each other; the implication is vacuous. -/
theorem OMA.solution : OMA.R_oeis_a217016_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro n hn hle
  omega
