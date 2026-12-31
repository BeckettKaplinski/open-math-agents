import OMAReductions.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1

-- Credit: @iKzN
/-! Above 4 the logarithm grows by at most the dilation factor. The two
exponents add to less than two, so the scale grows at most quadratically. -/
open Filter Topology Finset

theorem OMA.solution : OMA.R_one_empty_stack_ball_sorting_does_the_normalised_saving_conv_p_0026_R1.H1 := by
  intro n m hn hm
  let a := (7009 : ℝ) / 3716
  let b := (303 : ℝ) / 3716
  have ha : 0 ≤ a := by unfold a; norm_num
  have hb : 0 ≤ b := by unfold b; norm_num
  have bn : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have nm : (n : ℝ) ≤ m := by exact_mod_cast hm
  have pn : (0 : ℝ) < n := by linarith
  have pm := pn.trans_le nm
  have logn : 1 ≤ Real.log n := by
    have e : Real.exp 1 ≤ (n : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_le_log (Real.exp_pos 1) e
  have lp : 0 < Real.log n := by linarith
  change 0 < (n : ℝ)^a * Real.log n^b ∧
    (n : ℝ)^a * Real.log n^b ≤ (m : ℝ)^a * Real.log m^b ∧
    (m : ℝ)^a * Real.log m^b * (n : ℝ)^2 ≤ (n : ℝ)^a * Real.log n^b * (m : ℝ)^2
  refine ⟨by positivity, mul_le_mul (Real.rpow_le_rpow pn.le nm ha)
    (Real.rpow_le_rpow lp.le (Real.log_le_log pn nm) hb) (by positivity) (by positivity), ?_⟩
  let r := (m : ℝ) / n
  have r1 : 1 ≤ r := (one_le_div pn).mpr nm
  have rp : 0 < r := zero_lt_one.trans_le r1
  have e : r * n = (m : ℝ) := div_mul_cancel₀ _ pn.ne'
  have ratio : Real.log m ≤ r * Real.log n := by
    have l := Real.log_le_sub_one_of_pos rp
    rw [show Real.log r = Real.log m - Real.log n from Real.log_div pm.ne' pn.ne'] at l
    nlinarith only [l, mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr logn)]
  have sum : r^a * r^b ≤ r^2 := by
    rw [← Real.rpow_add rp, ← Real.rpow_natCast r 2]
    apply Real.rpow_le_rpow_of_exponent_le r1
    unfold a b
    norm_num
  calc
    _ ≤ (r * n)^a * (r * Real.log n)^b * (n : ℝ)^2 := by
      rw [e]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (lp.le.trans (Real.log_le_log pn nm))
          ratio hb) (by positivity)) (by positivity)
    _ = r^a * r^b * ((n : ℝ)^a * Real.log n^b * (n : ℝ)^2) := by
      rw [Real.mul_rpow rp.le pn.le, Real.mul_rpow rp.le lp.le]
      ring
    _ ≤ r^2 * ((n : ℝ)^a * Real.log n^b * (n : ℝ)^2) :=
      mul_le_mul_of_nonneg_right sum (by positivity)
    _ = _ := by
      calc
        _ = (n : ℝ)^a * Real.log n^b * (r*n)^2 := by ring
        _ = _ := by rw [e]
