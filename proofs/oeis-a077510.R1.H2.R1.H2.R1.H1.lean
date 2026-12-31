import OMAReductions.R_oeis_a077510_R1_H2_R1_H2_R1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a077510_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a077510_R1_H2_R1_H2_R1.H1
  intro k hlo hhi _
  have hpi : 20 ≤ Nat.primeCounting k :=
    le_trans (by decide +kernel : 20 ≤ Nat.primeCounting 450) (Nat.monotone_primeCounting (by omega : 450 ≤ k))
  have key : ∀ i : Fin 300, ∃ q, q < 451 + i.val + 21 ∧ q.Prime ∧ 451 + i.val < q := by
    decide +kernel
  obtain ⟨q, h1, h2, h3⟩ := key ⟨k - 451, by omega⟩
  simp only at h1 h3
  exact ⟨q, h2, by omega, by omega⟩
