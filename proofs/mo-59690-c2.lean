import OMAStatements.S_mo_59690_c2

open MeasureTheory Set OMA.S_mo_59690_c2

namespace Reaction

private def w (x : ℝ) := (x * (1 - x)) ^ 2
private def dw (x : ℝ) := 2 * (x * (1 - x)) * (1 - 2*x)
private def ddw (x : ℝ) := 2 - 12 * (x * (1 - x))

private lemma w_deriv (x : ℝ) : HasDerivAt w (dw x) x := by
  unfold w dw
  convert! ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)).pow 2 using 1
  simp only [Pi.mul_apply]
  ring

private lemma dw_deriv (x : ℝ) : HasDerivAt dw (ddw x) x := by
  unfold dw ddw
  have h := hasDerivAt_id' x
  convert! (((h.mul (h.const_sub 1)).const_mul 2).mul
    ((h.const_mul 2).const_sub 1)) using 1
  simp only [Pi.mul_apply]
  ring

private lemma w_mass : (∫ x in Icc (0 : ℝ) 1, w x) = 1/30 := by
  let F := fun x : ℝ => x^3 / 3 - x^4 / 2 + x^5 / 5
  have hd : ∀ x : ℝ, HasDerivAt F (w x) x := by
    intro x
    have h := hasDerivAt_id' x
    unfold F w
    convert! (((h.pow 3).div_const 3).sub ((h.pow 4).div_const 2)).add
      ((h.pow 5).div_const 5) using 1
    ring
  have hw : Continuous w := by unfold w; fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hw.intervalIntegrable 0 1)]
  norm_num [F]

-- 时间截断的导数项和扩散项都可以用五次反应项控制。
private lemma estimate {k B s v : ℝ} (hk : 0 < k) (hb : 1 ≤ B) (hkB : 20 ≤ k*B)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hv : 0 ≤ v) (x : ℝ) :
    -20 * B * w x ≤ v * (-2 * s * w x + s^2 * ddw x) + k * v^5 * s^2 * w x := by
  have hw : 0 ≤ w x := sq_nonneg _
  have hd : 0 ≤ ddw x + 18 * w x := by
    unfold ddw w
    nlinarith only [sq_nonneg (1 - 3*(x*(1-x)))]
  have hy : 20 * (s*v) ≤ 20 * B + k * v^5 * s^2 := by
    rcases le_total (s*v) B with h | h
    · linarith [show 0 ≤ k*v^5*s^2 by positivity]
    have hv1 : 1 ≤ v := by nlinarith
    have hv3 : 1 ≤ v^3 := one_le_pow₀ hv1
    have hm : 20 ≤ k * (s*v) * v^3 :=
      hkB.trans ((mul_le_mul_of_nonneg_left h hk.le).trans
        (le_mul_of_one_le_right (by positivity) hv3))
    nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ s*v by positivity), hb]
  have ht : 0 ≤ s - s^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right hy hw,
    mul_nonneg (show 0 ≤ v*s^2 by positivity) hd,
    mul_nonneg (show 0 ≤ v*w x by positivity) ht]

end Reaction

open Reaction

theorem OMA.solution : type_of% @OMA.S_mo_59690_c2.main := by
  intro k hk
  let B := 1 + 20/k
  have hb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hkB : 20 ≤ k * B := by
    unfold B
    field_simp
    linarith
  let I := Icc (0 : ℝ) 1
  let f := I.indicator (fun _ => 21 * B)
  refine ⟨f, memLp_indicator_const 2 measurableSet_Icc _ (.inr (isCompact_Icc.measure_lt_top.ne)), ?_, ?_⟩
  · intro x
    by_cases h : x ∈ I
    · simp only [f, indicator_of_mem h]
      linarith
    · simp [f, h]
  rintro ⟨u, hu⟩
  have hη (t : ℝ) : HasDerivAt (fun y : ℝ => (1-y)^2) (-2*(1-t)) t := by
    convert! ((hasDerivAt_id' t).const_sub 1).pow 2 using 1
    ring
  obtain ⟨hi, hj, he⟩ := (hu.2.2.2 0 1 zero_lt_one).2
    (fun t => (1-t)^2) (fun t => -2*(1-t)) w dw ddw hη (by fun_prop)
    (by norm_num) w_deriv dw_deriv (by unfold ddw; fun_prop)
    (by norm_num [w]) (by norm_num [w]) (by norm_num [dw]) (by norm_num [dw])
  have hf : (∫ x in I, f x * w x) = 21 * B * (1/30) := by
    rw [← w_mass, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    simp only [f, indicator_of_mem (show x ∈ I from hx)]
  have hi' : IntegrableOn (fun _ : ℝ => -20 * B * (1/30)) I volume :=
    integrableOn_const (isCompact_Icc.measure_lt_top.ne)
  have hl := integral_mono_ae hi' hi (by
    filter_upwards [hj, ae_restrict_mem (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with t ht htI
    change -20 * B * (1/30) ≤ _
    rw [← w_mass, ← integral_const_mul]
    have hc : Continuous (fun x => -20 * B * w x) := by unfold w; fun_prop
    apply integral_mono_ae hc.integrableOn_Icc ht
    filter_upwards [ae_restrict_of_ae (hu.1 t htI).2] with x hx
    exact estimate hk hb hkB (sub_nonneg.mpr htI.2) (sub_le_self _ htI.1) hx x)
  unfold I at hf hl
  rw [setIntegral_const, Real.volume_real_Icc, smul_eq_mul] at hl
  rw [hf] at he
  norm_num at hl he
  linarith
