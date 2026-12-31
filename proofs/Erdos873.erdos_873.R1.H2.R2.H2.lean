import OMAReductions.R_Erdos873_erdos_873_R1_H2_R2

/-! The two powers combine to a positive power, which dominates any fixed multiple of log. -/

open Filter

theorem OMA.solution : OMA.R_Erdos873_erdos_873_R1_H2_R2.H2 := by
  intro d k hd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from hd)
  have hexp : (1 : ℝ) / d + -(1 : ℝ) / (2 * d) = 1 / (2 * d) := by
    field_simp
    ring
  have htop : Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h := ((isLittleO_log_rpow_atTop (show 0 < (1 : ℝ) / (2 * d) by positivity)).const_mul_left
    (k : ℝ)).tendsto_div_nhds_zero.comp htop
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with m hm
  have hx : 0 < ((2 ^ m : ℕ) : ℝ) := by positivity
  rw [← Real.rpow_add hx, hexp]
  exact (div_lt_one (Real.rpow_pos_of_pos hx _)).mp hm
