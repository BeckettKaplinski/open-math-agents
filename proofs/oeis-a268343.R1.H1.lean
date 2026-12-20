import OMAReductions.R_oeis_a268343_R1

/-! The prime-counting estimates give the desired relative density. -/

open Filter OMA.S_oeis_a268343

theorem OMA.solution : OMA.R_oeis_a268343_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun x hn => ?_⟩
  have h2 : ((k : ℝ) + 1) * |4 * ((OMA.S_oeis_a268343.hermitCount x : ℝ) : ℝ) - 1 * ((Nat.primeCounting x : ℝ) : ℝ)| < 4 * ((Nat.primeCounting x : ℝ) : ℝ) := by
    exact_mod_cast hN x hn
  show dist (((OMA.S_oeis_a268343.hermitCount x : ℝ) : ℝ) / ((Nat.primeCounting x : ℝ) : ℝ)) _ < ε
  generalize ((OMA.S_oeis_a268343.hermitCount x : ℝ) : ℝ) = c at h2 ⊢
  generalize ((Nat.primeCounting x : ℝ) : ℝ) = d at h2 ⊢
  have hd : 0 < d := by nlinarith [abs_nonneg (4 * c - 1 * d)]
  rw [Real.dist_eq, show c / d - 1 / 4 = (4 * c - 1 * d) / (4 * d) by field_simp, abs_div,
    abs_of_pos (by linarith : (0 : ℝ) < 4 * d), div_lt_iff₀ (by linarith)]
  rw [div_lt_iff₀ (by positivity)] at hk
  nlinarith [mul_pos hd (sub_pos.2 hk), (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
