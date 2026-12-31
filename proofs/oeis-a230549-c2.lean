import OMAStatements.S_oeis_a230549_c2

open OMA.S_oeis_a230549_c2 PowerSeries

/-- 在 7 × 7 方阵中错开相邻列的图案，可放下八个双心。 -/
private def eight : Finset (ℕ × ℕ) :=
  {(0, 3), (1, 0), (1, 4), (2, 1), (3, 4), (4, 0), (5, 1), (5, 4)}

private theorem seven_bound : a 7 ≤ 17 := by
  unfold a
  apply Nat.sInf_le
  refine ⟨eight, ?_, ?_⟩
  · unfold IsPacking
    decide
  · decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a230549_c2.main) := by
  intro h
  ring_nf at h
  have hc (n : ℕ) := congrArg (coeff (R := ℤ) n) h
  simp [← map_ofNat C, -eq_intCast, coeff_mul_X_pow'] at hc
  have h2 := hc 2
  have h3 := hc 3
  have h4 := hc 4
  have h5 := hc 5
  have h7 := hc 7
  norm_num at h2 h3 h4 h5 h7
  have forced : a 7 = 21 := by omega
  exact (by decide : ¬ (21 : ℕ) ≤ 17) (forced ▸ seven_bound)
