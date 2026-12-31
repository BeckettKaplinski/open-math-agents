import OMAStatements.S_mo_273258_c2

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_273258_c2.main := by
  intro a d r h s X k b hs hX hk hb stimulus sigmoid F G H
  have hS : 0 < s * X := mul_pos hs hX
  have hlim : Tendsto stimulus atTop (𝓝 (s * X)) := by
    have ht : Tendsto (fun P : ℝ ↦ k + P) atTop atTop := by
      refine tendsto_atTop.2 fun y ↦ ?_
      filter_upwards [eventually_ge_atTop (y - k)] with P hp
      linarith
    have hz : Tendsto (fun P : ℝ ↦ k / (k + P)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    rw [sub_zero] at hl
    have hm := hl.const_mul (s * X)
    rw [mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hp
    dsimp [stimulus]
    field_simp
    ring
  have hf : Tendsto F atTop (𝓝 (a + s * X - d * X)) :=
    (tendsto_const_nhds.add hlim).sub tendsto_const_nhds
  have df (P : ℝ) (hp : 0 ≤ P) :
      HasDerivAt F (s * X * k / (k + P)^2) P := by
    have hd := (hasDerivAt_id' P).div ((hasDerivAt_id' P).const_add k)
      (show k + P ≠ 0 by positivity)
    rw [show s * X * k / (k + P)^2 =
      s * X * ((1 * (k + P) - P * 1) / (k + P)^2) by ring]
    exact ((hd.const_mul (s * X)).const_add a).sub_const (d * X)
  have dg (P : ℝ) : deriv G P =
      s * X * b * Real.exp (b * (k - P)) / (1 + Real.exp (b * (k - P)))^2 := by
    have he := (((hasDerivAt_id' P).const_sub k).const_mul b).exp
    have hd := (hasDerivAt_const P (s * X)).div (he.const_add 1)
      (show 1 + Real.exp (b * (k - P)) ≠ 0 by positivity)
    convert (((hd.const_add a).sub_const (d * X)).deriv) using 1
    <;> simp [G, sigmoid]
    ring
  refine ⟨hlim, ?_, ?_, ?_, ?_, ?_, ?_, df, ?_, ?_, hf, ?_⟩
  · have ht : Tendsto (fun P : ℝ ↦ k - P) atTop atBot := by
      refine tendsto_atBot.2 fun y ↦ ?_
      filter_upwards [eventually_ge_atTop (k - y)] with P hp
      linarith
    have he := Real.tendsto_exp_atBot.comp (ht.const_mul_atBot hb)
    have hl := (tendsto_const_nhds (x := s * X)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add he) (by norm_num)
    simpa [sigmoid, Function.comp_def, Pi.div_def] using hl
  · dsimp [stimulus]
    field_simp
    ring
  · simp [sigmoid, one_add_one_eq_two]
  · simp [F, stimulus]
  · have hpos : 0 < sigmoid 0 := by unfold sigmoid; positivity
    unfold G
    linarith
  · intro P hp
    have lo : 0 ≤ stimulus P := by unfold stimulus; positivity
    have hi : stimulus P < s * X :=
      mul_lt_of_lt_one_right hS ((div_lt_one (by positivity : 0 < k + P)).2 (by linarith))
    unfold F
    constructor <;> linarith
  · intro P hp Q hq hpq
    change 0 ≤ P at hp
    change 0 ≤ Q at hq
    rw [(df P hp).deriv, (df Q hq).deriv]
    exact div_lt_div_of_pos_left (by positivity) (by positivity)
      (pow_lt_pow_left₀ (by linarith) (by positivity) (by decide))
  · rw [dg, dg, sub_zero, sub_self, mul_zero, Real.exp_zero]
    have he : 1 < Real.exp (b * k) := Real.one_lt_exp_iff.mpr (by positivity)
    have hh := mul_pos (show 0 < s * X * b by positivity) (sq_pos_of_pos (sub_pos.mpr he))
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
    linarith only [hh]
  · intro hr
    have hn := sub_ne_zero.mpr hr
    refine (hf.div_const (r - h * X)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hp
    have eq : H P = P * (r - h * X) := by unfold H; ring
    rw [eq]
    field_simp
