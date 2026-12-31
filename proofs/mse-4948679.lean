import OMAStatements.S_mse_4948679

/-!
Source: https://math.stackexchange.com/questions/4948679
Previous Lean proof:
https://github.com/lefttosolve2/open-math-agents/blob/f96af06f28f54162e908429948d0663e4311a846/proofs/mse-4948679.lean
The interval oscillation estimate gives the constant 3.
-/

namespace OMA.Mse4948679

open MeasureTheory Set

private lemma interval_abs_le {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable (fun x => (g x)^2) volume 0 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    |∫ x in a..b, g x| ≤ Real.sqrt (∫ x in (0 : ℝ)..1, (g x)^2) := by
  by_cases hi : IntervalIntegrable g volume a b
  · let I : ℝ := ∫ x in a..b, g x
    have hsq : IntervalIntegrable (fun x => (g x)^2) volume a b := hg.mono_set (by
      simpa only [uIcc_of_le hab, uIcc_of_le zero_le_one] using Icc_subset_Icc ha hb)
    have henergy := intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall fun x => sq_nonneg (g x)) hg
    have hy := intervalIntegral.integral_mono_on hab (hi.const_mul (2 * I))
      (hsq.add (intervalIntegrable_const (c := I^2))) (fun x _ => by
        change (2 * I) * g x ≤ (g x)^2 + I^2
        nlinarith only [sq_nonneg (g x - I)])
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hsq intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hy
    change (2 * I) * I ≤ (∫ x in a..b, (g x)^2) + (b - a) * I^2 at hy
    have hlen := mul_le_mul_of_nonneg_right (by linarith : b - a ≤ 1) (sq_nonneg I)
    exact (Real.sqrt_sq_eq_abs I) ▸ Real.sqrt_le_sqrt (by nlinarith only [hy, henergy, hlen])
  · rw [intervalIntegral.integral_undef hi, abs_zero]
    exact Real.sqrt_nonneg _

-- Normalization gives two witnesses bracketing the unit value.
private lemma normalized_gap {f : ℝ → ℝ} {D : ℝ}
    (hi : IntervalIntegrable (fun x => (f x)^2) volume 0 1)
    (hf : (∫ x in (0 : ℝ)..1, (f x)^2) = 1)
    (osc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ D)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |(|f x|) - 1| ≤ D := by
  obtain ⟨y, hy, h⟩ := exists_le_setAverage (by simp) (by simp) hi.1
  obtain ⟨z, hz, k⟩ := exists_setAverage_le (by simp) (by simp) hi.1
  rw [intervalIntegral.integral_of_le zero_le_one] at hf
  simp [setAverage_eq, hf, measureReal_def] at h k
  have u := (abs_sub_abs_le_abs_sub _ _).trans (osc x hx y (Ioc_subset_Icc_self hy))
  have v := (abs_sub_abs_le_abs_sub _ _).trans (osc z (Ioc_subset_Icc_self hz) x hx)
  exact abs_le.mpr ⟨by nlinarith [sq_abs (f z), abs_nonneg (f z)], by nlinarith [sq_abs (f y)]⟩

private lemma entropy_bound {x E : ℝ} (hE : 0 ≤ E) (hd : (|x| - 1)^2 ≤ E) :
    x^2 * Real.log (x^2) ≤ (1 + E) * x^2 + (2 * E - 1) := by
  rw [← sq_abs x]
  let u := |x|
  rcases (abs_nonneg x).eq_or_lt with h | h
  · simp [← h] at hd ⊢
    linarith
  rw [Real.log_pow, Nat.cast_ofNat]
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) (sq_nonneg u)
  have hq := mul_le_mul hd (by nlinarith [sq_nonneg (u-1)] : 2*u+1 ≤ u^2+2)
    (show 0 ≤ 2*u+1 by positivity) hE
  change (u-1)^2 * _ ≤ _ at hq
  nlinarith only [hl,hq]

private theorem interval_log_sobolev (f g : ℝ → ℝ)
    (hg : IntervalIntegrable (fun x => (g x)^2) volume 0 1)
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, f x - f 0 = ∫ t in (0 : ℝ)..x, g t)
    (hf : (∫ x in (0 : ℝ)..1, (f x)^2) = 1) :
    (∫ x in (0 : ℝ)..1, (f x)^2 * Real.log ((f x)^2)) ≤
      3 * (∫ x in (0 : ℝ)..1, (g x)^2) := by
  let E := ∫ x in (0 : ℝ)..1, (g x)^2
  have hE : 0 ≤ E := intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg (g x))
  have hosc_le (x y : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
      (hyx : y ≤ x) : |f x - f y| ≤ Real.sqrt E := by
    rw [← sub_sub_sub_cancel_right (f x) (f y) (f 0), hp x hx, hp y hy]
    by_cases hxi : IntervalIntegrable g volume 0 x
    · have hyi : IntervalIntegrable g volume 0 y := hxi.mono_set (by
        simpa only [uIcc_of_le hy.1, uIcc_of_le hx.1] using Icc_subset_Icc le_rfl hyx)
      rw [intervalIntegral.integral_interval_sub_left hxi hyi]
      exact interval_abs_le hg hy.1 hyx hx.2
    · rw [intervalIntegral.integral_undef hxi, zero_sub, abs_neg]
      exact interval_abs_le hg le_rfl hy.1 hy.2
  have hosc (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      |f x - f y| ≤ Real.sqrt E := by
    rcases le_total y x with h | h
    · exact hosc_le x y hx hy h
    · rw [abs_sub_comm]; exact hosc_le y x hy hx h
  by_cases hi : IntervalIntegrable (fun x => (f x)^2 * Real.log ((f x)^2)) volume 0 1
  · have hfi := intervalIntegral.intervalIntegrable_of_integral_ne_zero (by simp [hf] :
      (∫ x in (0 : ℝ)..1, (f x)^2) ≠ 0)
    have hscaled := hfi.const_mul (1 + E)
    calc
      _ ≤ ∫ x in (0 : ℝ)..1, (1 + E) * (f x)^2 + (2 * E - 1) := by
        refine intervalIntegral.integral_mono_on zero_le_one hi (hscaled.add intervalIntegrable_const) (fun x hx => ?_)
        refine entropy_bound hE ?_
        have h := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg E)).2
          (normalized_gap hfi hf hosc hx)
        simpa only [sq_abs, Real.sq_sqrt hE] using h
      _ = _ := by
        rw [intervalIntegral.integral_add hscaled intervalIntegrable_const,
          intervalIntegral.integral_const_mul, hf, intervalIntegral.integral_const]
        change (1 + E) * 1 + ((1 : ℝ) - 0) • (2 * E - 1) = 3 * E
        simp only [sub_zero, one_smul, mul_one]
        ring
  · rw [intervalIntegral.integral_undef hi]
    exact mul_nonneg (by norm_num) hE

end OMA.Mse4948679

theorem OMA.solution : type_of% @OMA.S_mse_4948679.main :=
  ⟨3, by norm_num, OMA.Mse4948679.interval_log_sobolev⟩
