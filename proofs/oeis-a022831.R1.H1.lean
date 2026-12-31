import OMAReductions.R_oeis_a022831_R1

-- Step oeis-a022831.R1.H1: hypothesis H1 of reduction oeis-a022831.R1
-- Credit: @PythonProgrammer77
-- H1 := ∀ (m : ℤ), m < 0 → {n : ℕ | a n = m}.Finite

theorem OMA.solution : OMA.R_oeis_a022831_R1.H1 := by
  intro m hm
  have nonneg (n : ℕ) : 0 ≤ OMA.S_oeis_a022831.a n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [OMA.S_oeis_a022831.a]
      split
      · exact add_nonneg ih (Int.natCast_nonneg _)
      · omega
  apply Set.finite_empty.subset
  intro n hn
  exact (hm.not_ge ((show OMA.S_oeis_a022831.a n = m from hn) ▸ nonneg n)).elim
