import OMAReductions.R_oeis_a383047_R1_H1_R1_H1_R1_H2_R1

-- Step oeis-a383047.R1.H1.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a383047.R1.H1.R1.H1.R1.H2.R1
-- Credit: @op200
-- H2 := ∀ d : ℕ, 304 < d → d ≤ 302 → ...

/-- The bounds 304 < d and d ≤ 302 contradict each other; the implication is vacuous. -/
theorem OMA.solution : OMA.R_oeis_a383047_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro d hd hle
  omega
