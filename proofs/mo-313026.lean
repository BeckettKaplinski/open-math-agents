import OMAStatements.S_mo_313026

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_313026.main := by
  intro Ω V G B T _ μ _ _ _ _ _ _ _ _ val grad D N S _ g gh f h u uh
    hDu huhS hDuh hu huh mesh C K hmesh hC hK hdual w hwS hDw lift hDlift
  have horth : ∀ v ∈ S, D v = 0 → inner ℝ (grad (u - uh)) (grad v) = 0 := by
    intro v hvS hDv
    rw [map_sub, inner_sub_left, hu v hDv, huh v hvS hDv, sub_self]
  have hcea : ‖grad (u - uh)‖ ≤ ‖grad (u - w)‖ := by
    have hvS : w - uh ∈ S := S.sub_mem hwS huhS
    have hDv : D (w - uh) = 0 := by rw [map_sub, hDw, hDuh, sub_self]
    have ho := horth (w - uh) hvS hDv
    have hsplit : grad (u - w) = grad (u - uh) - grad (w - uh) := by
      simp [← map_sub]
    have hsq : ‖grad (u - w)‖ ^ 2 = ‖grad (u - uh)‖ ^ 2 + ‖grad (w - uh)‖ ^ 2 := by
      rw [hsplit, norm_sub_sq_real, ho]
      ring
    nlinarith [norm_nonneg (grad (u - uh)), norm_nonneg (grad (u - w)),
      sq_nonneg ‖grad (w - uh)‖]
  refine ⟨hcea, ?_⟩
  let q : Lp ℝ 2 μ := val (u - uh - lift)
  obtain ⟨z, hDz, hz, hgz, zh, hzhS, hDzh, hzzh⟩ := hdual q
  have hq_sq : ‖q‖ ^ 2 ≤ (C * mesh * ‖grad (u - w)‖ + K * ‖grad lift‖) * ‖q‖ := by
    have hD_err : D (u - uh - lift) = 0 := by
      rw [map_sub, map_sub, hDu, hDuh, hDlift]
      abel
    have h1 : ‖q‖ ^ 2 = inner ℝ (grad (u - uh - lift)) (grad z) := by
      rw [← real_inner_self_eq_norm_sq, hz (u - uh - lift) hD_err]
    have h2 : inner ℝ (grad (u - uh - lift)) (grad z) =
        inner ℝ (grad (u - uh)) (grad (z - zh)) - inner ℝ (grad lift) (grad z) := by
      have ho : inner ℝ (grad u) (grad zh) - inner ℝ (grad uh) (grad zh) = 0 := by
        simpa [map_sub, inner_sub_left] using horth zh hzhS hDzh
      simp only [map_sub, inner_sub_left, inner_sub_right]
      linarith [ho]
    rw [h1, h2]
    have hcs1 : inner ℝ (grad (u - uh)) (grad (z - zh)) ≤ ‖grad (u - uh)‖ * ‖grad (z - zh)‖ :=
      real_inner_le_norm _ _
    have hcs2 : -inner ℝ (grad lift) (grad z) ≤ ‖grad lift‖ * ‖grad z‖ := by
      have := real_inner_le_norm (-grad lift) (grad z)
      simpa [inner_neg_left, norm_neg] using this
    have hb1 : ‖grad (u - uh)‖ * ‖grad (z - zh)‖ ≤ ‖grad (u - w)‖ * (C * mesh * ‖q‖) :=
      mul_le_mul hcea hzzh (norm_nonneg _) (norm_nonneg _)
    have hb2 : ‖grad lift‖ * ‖grad z‖ ≤ ‖grad lift‖ * (K * ‖q‖) :=
      mul_le_mul_of_nonneg_left hgz (norm_nonneg _)
    linarith
  have hq_le : ‖q‖ ≤ C * mesh * ‖grad (u - w)‖ + K * ‖grad lift‖ := by
    by_cases hq0 : ‖q‖ = 0
    · rw [hq0]
      positivity
    · have hqpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq0)
      nlinarith
  have htri : ‖val (u - uh)‖ ≤ ‖q‖ + ‖val lift‖ := by
    have heq : val (u - uh) = q + val lift := by
      simp [q, map_sub]
    rw [heq]
    exact norm_add_le _ _
  linarith
