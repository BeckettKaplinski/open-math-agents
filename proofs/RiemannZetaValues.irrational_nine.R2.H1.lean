import OMAReductions.R_RiemannZetaValues_irrational_nine_R2

-- Step RiemannZetaValues.irrational_nine.R2.H1: hypothesis H1 of reduction RiemannZetaValues.irrational_nine.R2
-- Credit: @BeckettKaplinski
-- H1 := (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9) =     (1 / 40320 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 8 / (1 + u)

open MeasureTheory Set Real

-- Under u = exp (-t) each moment becomes a rescaled gamma integral.
private lemma logMomentNine (n : ℕ) :
    (∫ u in Ioo (0 : ℝ) 1, (-log u)^8 * u^n) = 40320 / ((n:ℝ)+1)^9 := by
  have im : (fun t : ℝ => exp (-t)) '' Ioi 0 = Ioo 0 1 := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos ht)⟩
    · intro hu
      exact ⟨-log u, neg_pos.mpr (log_neg hu.1 hu.2), by simp only [neg_neg, exp_log hu.1]⟩
  have der : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x => exp (-x))
      (exp (-t) * -1) (Ioi 0) t :=
    fun t _ => (hasDerivAt_id' t).neg.exp.hasDerivWithinAt
  have inj : InjOn (fun t : ℝ => exp (-t)) (Ioi 0) :=
    fun _ _ _ _ h => neg_injective (exp_injective h)
  rw [← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj]
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (show (0 : ℝ) < 9 by norm_num) (show 0 < (n:ℝ)+1 by positivity)
  have fac : Gamma 9 = 40320 := by
    convert Gamma_nat_eq_factorial 8 using 1 <;> norm_num [Nat.factorial]
  rw [fac, show (9:ℝ)-1 = ↑(8:ℕ) by norm_num, show (9:ℝ) = ↑(9:ℕ) by norm_num] at hg
  simp only [Real.rpow_natCast] at hg
  refine Eq.trans ?_ (hg.trans (by rw [div_pow, one_pow]; ring))
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul, mul_neg_one, abs_neg, abs_of_pos (exp_pos _), log_exp, neg_neg]
  rw [show -(((n:ℝ)+1)*t) = -t + (n:ℝ)*(-t) by ring, exp_add, exp_nat_mul]
  ring

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_nine_R2.H1 := by
  unfold OMA.R_RiemannZetaValues_irrational_nine_R2.H1
  let F := fun (n : ℕ) (u : ℝ) => (-1:ℝ)^n * ((-log u)^8 * u^n)
  have hInt (n : ℕ) : IntegrableOn (F n) (Ioo 0 1) := by
    apply Integrable.const_mul
    by_contra h
    have hn := logMomentNine n
    rw [integral_undef h] at hn
    exact (ne_of_gt (by positivity : (0:ℝ) < 40320 / ((n:ℝ)+1)^9)) hn.symm
  have hSum : Summable (fun n => ∫ u in Ioo (0:ℝ) 1, ‖F n u‖) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < 9 by decide))
    refine (h.mul_left 40320).congr fun n => ?_
    refine Eq.trans ?_ (Eq.symm (setIntegral_congr_fun measurableSet_Ioo
      (g := fun u : ℝ => (-log u)^8 * u^n) ?_))
    · rw [logMomentNine, Nat.cast_add, Nat.cast_one]; ring
    · intro u hu
      have hu0 : 0 < u := hu.1
      simp [F, abs_of_pos hu0, abs_of_neg (log_neg hu0 hu.2)]
  rw [show (∫ u in Ioo (0:ℝ) 1, (-log u)^8 / (1 + u)) =
      ∫ u in Ioo (0:ℝ) 1, ∑' n, F n u from ?_]
  · rw [← integral_tsum_of_summable_integral_norm hInt hSum, ← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold F
    rw [integral_const_mul, logMomentNine]
    ring
  · apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    have h : ‖-u‖ < 1 := by rw [norm_neg, Real.norm_eq_abs, abs_of_pos hu.1]; exact hu.2
    have he (n : ℕ) : F n u = (-log u)^8 * (-u)^n := by
      unfold F
      rw [← neg_one_mul u, mul_pow]
      ring
    simp_rw [he]
    rw [tsum_mul_left, tsum_geometric_of_norm_lt_one h, sub_neg_eq_add, div_eq_mul_inv]
