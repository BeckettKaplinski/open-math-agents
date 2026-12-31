import OMAReductions.R_oeis_a120337_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a120337.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a120337.R1.H1.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ r : ℕ, 302 < r → r ≤ 301 → ...

/-- The bounds 302 < r and r ≤ 301 contradict each other; the implication is vacuous. -/
theorem OMA.solution : OMA.R_oeis_a120337_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro r hr hle
  omega
