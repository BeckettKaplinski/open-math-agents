import OMAReductions.R_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture_R1

theorem OMA.solution : OMA.R_opg_a_sextic_counterexample_to_eulers_sum_of_powers_conjecture_R1.H2 := by
  intro u v s d hlt hpar hs hd
  obtain ⟨y, rfl⟩ : ∃ y, s = d + 2 * y := ⟨(s - d) / 2, by omega⟩
  have hy : 0 < y := by omega
  refine ⟨d + y, y, by omega, hy, ?_, ?_⟩ <;> nlinarith
