import OMAReductions.R_oeis_a057812_c2_R1

-- Step oeis-a057812-c2.R1.H1: hypothesis H1 of reduction oeis-a057812-c2.R1
-- Credit: @PythonProgrammer77
-- H1 := ∀ (ε : ℝ), ε < 0 → 0 < ε → ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (8 + ε) * n

theorem OMA.solution : OMA.R_oeis_a057812_c2_R1.H1 := by
  intro ε hneg hpos
  exact (lt_asymm hneg hpos).elim
