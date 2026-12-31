import OMAStatements.S_mo_407264_c2

open OMA.S_mo_407264_c2 Filter Topology

namespace MO407264

private theorem rad_ge (w : ℂ) : 1 ≤ radius w := by
  have h := norm_sub_le w (w - 4)
  rw [sub_sub_cancel] at h
  norm_num at h
  unfold radius
  linarith

private theorem cont (l : ℝ) : Continuous (objective l) := by
  have h : Continuous (fun w : ℂ => Real.arcosh (radius w)) :=
    Real.continuousOn_arcosh.comp_continuous (by unfold radius; fun_prop) rad_ge
  exact (h.comp (show Continuous (fun z : ℂ => z^2 + Complex.I * l * z) by fun_prop)).sub
    (h.comp (show Continuous (fun z : ℂ => z^2 - Complex.I * l * z) by fun_prop))

private theorem compare_rad (u v : ℂ) (c : ℝ) (hc : 1 ≤ c)
    (h : radius u ≤ c * radius v) :
    Real.arcosh (radius u) - Real.arcosh (radius v) ≤ Real.arcosh c := by
  have hv := rad_ge v
  apply sub_le_iff_le_add.mpr
  have hp := add_nonneg (Real.arcosh_nonneg hc) (Real.arcosh_nonneg hv)
  rw [← Real.arcosh_cosh hp]
  apply (Real.arcosh_le_arcosh (by linarith [rad_ge u]) (Real.cosh_pos _)).2
  rw [Real.cosh_add, Real.cosh_arcosh hc, Real.cosh_arcosh hv,
    Real.sinh_arcosh hc, Real.sinh_arcosh hv]
  exact h.trans (le_add_of_nonneg_right (by positivity))

private theorem at_pole (l : ℝ) :
    objective l (Complex.I * l) = Real.arcosh (1 + |l|^2) := by
  have e : (Complex.I * l)^2 = ((-(l^2) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  have e₁ : (Complex.I * l)^2 + Complex.I * l * (Complex.I * l) =
      ((-(2*l^2) : ℝ) : ℂ) := by
    rw [← sq (Complex.I * l), e]; push_cast; ring
  have e₂ : (Complex.I * l)^2 - Complex.I * l * (Complex.I * l) = 0 := by ring
  have e₃ : ((-(2*l^2) : ℝ) : ℂ) - 4 = ((-(2*l^2+4) : ℝ) : ℂ) := by push_cast; ring
  have r : radius 0 = 1 := by norm_num [radius]
  unfold objective
  rw [e₁, e₂, r, Real.arcosh_zero, sub_zero, sq_abs]
  congr 1
  unfold radius
  rw [e₃, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_neg, abs_of_nonneg (show 0 ≤ 2*l^2 by positivity),
    abs_of_nonneg (show 0 ≤ 2*l^2+4 by positivity)]
  ring

private theorem outside (l : ℝ) (hl : 0 < |l|) (z : ℂ)
    (hz : |l| + 4 / |l| ≤ ‖z‖) :
    objective l z ≤ objective l (Complex.I * l) := by
  rw [at_pole]
  apply compare_rad _ _ _ (by nlinarith [sq_nonneg |l|])
  let t := Complex.I * l * z
  have ht : ‖t‖ = |l| * ‖z‖ := by simp [t]
  have low : 4 * ‖z‖ ≤ ‖z^2 - t‖ * |l| := by
    have a := (div_le_iff₀ hl).mp (show 4 / |l| ≤ ‖z‖ - |l| by linarith)
    have b := norm_sub_norm_le (z^2) t
    rw [norm_pow, ht] at b
    linarith only [mul_le_mul_of_nonneg_right a (norm_nonneg z),
      mul_le_mul_of_nonneg_right b hl.le]
  have step (w : ℂ) : ‖w + t‖ ≤ ‖w - t‖ + 2 * (|l| * ‖z‖) := by
    calc
      _ = ‖w - t + (t + t)‖ := by congr 1; ring
      _ ≤ _ := by linarith [norm_add_le (w - t) (t + t), norm_add_le t t]
  have h := step (z^2 - 4)
  rw [show z^2 - 4 + t = z^2 + t - 4 by ring,
      show z^2 - 4 - t = z^2 - t - 4 by ring] at h
  change radius (z^2 + t) ≤ (1 + |l|^2) * radius (z^2 - t)
  unfold radius
  linarith only [h, step (z^2), mul_le_mul_of_nonneg_right low hl.le,
    mul_nonneg (sq_nonneg |l|) (norm_nonneg (z^2 - t - 4))]

private theorem attained (l : ℝ) : ∃ z, ∀ w, objective l w ≤ objective l z := by
  by_cases hl : l = 0
  · subst l
    exact ⟨0, by simp [objective]⟩
  have hp := abs_pos.mpr hl
  let R := |l| + 4 / |l|
  have hm : Complex.I * l ∈ Metric.closedBall (0 : ℂ) R := by
    simp only [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMaxOn
    ⟨_, hm⟩ (cont l).continuousOn
  refine ⟨z, fun w => ?_⟩
  rcases le_total ‖w‖ R with hw | hw
  · exact hz (by simpa using hw : w ∈ Metric.closedBall (0 : ℂ) R)
  · exact (outside l hp w hw).trans (hz hm)

private theorem approximate (l : ℝ) (z : ℂ) (b : ℝ) (hb : b < objective l z) :
    ∃ k, b < objective l (sample k) := by
  let g : ℝ × ℝ → ℂ := fun p => p.1 + p.2 * Complex.I
  have hg : Continuous g := by unfold g; fun_prop
  have ho : IsOpen {p | b < objective l (g p)} :=
    isOpen_lt continuous_const ((cont l).comp hg)
  have hd : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  obtain ⟨p, hp⟩ := (hd.prodMap hd).exists_mem_open ho
    ⟨(z.re, z.im), by change b < objective l (↑z.re + ↑z.im * Complex.I)
                      rwa [Complex.re_add_im]⟩
  obtain ⟨k, hk⟩ := (Denumerable.eqv (ℚ × ℚ)).symm.surjective p
  change Denumerable.ofNat (ℚ × ℚ) k = p at hk
  refine ⟨k, ?_⟩
  simp only [sample, hk]
  change b < objective l (↑(p.1 : ℝ) + ↑(p.2 : ℝ) * Complex.I) at hp
  push_cast at hp
  exact hp

private theorem lower (l : ℝ) (k n : ℕ) (hk : k < n) :
    objective l (sample k) ≤ term l n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  unfold term
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ)^2)).2
  rw [mul_comm, ← Real.log_exp ((n : ℝ)^2 * objective l (sample k))]
  apply Real.log_le_log (Real.exp_pos _)
  exact Finset.single_le_sum (f := fun j => Real.exp ((n : ℝ)^2 * objective l (sample j)))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_range.mpr hk)

private theorem upper (l M : ℝ) (hm : ∀ z, objective l z ≤ M) (n : ℕ) (hn : 0 < n) :
    term l n ≤ M + 1 / (n : ℝ) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  let f := fun k => Real.exp ((n : ℝ)^2 * objective l (sample k))
  have hpos : 0 < ∑ k ∈ Finset.range n, f k :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, Finset.mem_range.mpr hn⟩
  have hsum : ∑ k ∈ Finset.range n, f k ≤ (n : ℝ) * Real.exp ((n : ℝ)^2 * M) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range n, Real.exp ((n : ℝ)^2 * M) :=
        Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hm (sample k)) (sq_nonneg _))
      _ = _ := by simp
  unfold term
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).2
  refine (Real.log_le_log hpos hsum).trans ?_
  rw [Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  have he : (M + 1 / (n : ℝ)) * (n : ℝ)^2 = (n : ℝ)^2 * M + n := by
    field_simp
  rw [he]
  linarith [Real.log_le_sub_one_of_pos hp]

theorem formula (l : ℝ) : Tendsto (term l) atTop (𝓝 (answer l)) ∧
    IsGreatest (Set.range (objective l)) (answer l) := by
  obtain ⟨z, hz⟩ := attained l
  have hlim : Tendsto (term l) atTop (𝓝 (objective l z)) := by
    refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨k, hk⟩ := approximate l z b hb
      filter_upwards [eventually_gt_atTop k] with n hn
      exact hk.trans_le (lower l k n hn)
    · have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      filter_upwards [eventually_gt_atTop 0,
        ht.eventually (gt_mem_nhds (sub_pos.mpr hb))] with n hn h
      exact (upper l _ hz n hn).trans_lt (by linarith)
  rw [answer, hlim.limUnder_eq]
  exact ⟨hlim, ⟨z, rfl⟩, by rintro _ ⟨w, rfl⟩; exact hz w⟩

end MO407264

theorem OMA.solution : type_of% @OMA.S_mo_407264_c2.main := MO407264.formula
