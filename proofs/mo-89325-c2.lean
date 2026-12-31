import OMAStatements.S_mo_89325_c2

open MeasureTheory Real
open OMA.S_mo_89325_c2

noncomputable section

private lemma integrand_norm (a b x : ℝ) :
    ‖integrand a b x‖ = (√(x ^ 2 + a ^ 2))⁻¹ * exp (-(x ^ 2) / 2) := by
  rw [integrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Complex.exp_add, norm_mul, Complex.norm_exp_ofReal,
    Complex.norm_exp_I_mul_ofReal, mul_one]

private lemma integrable_iff (a b : ℝ) : Integrable (integrand a b) ↔ a ≠ 0 := by
  constructor
  · intro h ha
    subst a
    have h₁ : IntervalIntegrable (integrand 0 b) volume 0 1 := h.intervalIntegrable
    have h₂ := h₁.norm.mul_continuousOn
      (g := fun x : ℝ => exp (x ^ 2 / 2)) (by fun_prop)
    have he : (fun x : ℝ => ‖integrand 0 b x‖ * exp (x ^ 2 / 2)) =
        (fun x : ℝ => ‖x⁻¹‖) := by
      funext x
      rw [integrand_norm, sq (0 : ℝ), zero_mul, add_zero, sqrt_sq_eq_abs,
        mul_assoc, ← exp_add, neg_div, neg_add_cancel, exp_zero, mul_one,
        norm_inv, Real.norm_eq_abs]
    rw [he, IntervalIntegrable.intervalIntegrable_norm_iff (by fun_prop),
      intervalIntegrable_inv_iff] at h₂
    simp at h₂
  · intro ha
    have hpos (x : ℝ) : 0 < √(x ^ 2 + a ^ 2) := by positivity
    refine ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul |a|⁻¹).mono'
      (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun x => ?_)
    · unfold integrand
      fun_prop (disch := intro x; exact (hpos x).ne')
    · rw [integrand_norm, show -(x ^ 2) / 2 = -(1 / 2) * x ^ 2 by ring]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply inv_anti₀ (abs_pos.mpr ha)
      rw [← sqrt_sq_eq_abs]
      exact sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/- 控制双级数各项绝对值之和。参数 r 随后取为 ‖w‖。 -/
private def envelope (z r t : ℝ) : ℝ :=
  exp (z - z * cosh t + 2 * r * cosh (t / 2))

private lemma half_le_cosh (t : ℝ) : |t / 2| ≤ cosh (t / 2) := by
  have h : |t / 2| ≤ |sinh (t / 2)| := by
    rw [abs_sinh]
    exact self_le_sinh_iff.mpr (abs_nonneg _)
  refine h.trans ?_
  rw [abs_le]
  constructor <;> rw [sinh_eq, cosh_eq] <;>
    linarith [exp_pos (t / 2), exp_pos (-(t / 2))]

private lemma double_cosh (t : ℝ) : cosh t = 2 * cosh (t / 2) ^ 2 - 1 := by
  calc
    cosh t = cosh (2 * (t / 2)) := by rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    _ = _ := by rw [cosh_two_mul, sinh_sq]; ring

private lemma envelope_integrable {z : ℝ} (hz : 0 < z) (r : ℝ) :
    Integrable (envelope z r) := by
  refine ((integrable_exp_neg_mul_sq (b := z / 4) (by positivity)).const_mul
    (exp (2 * z + r ^ 2 / z))).mono' (by unfold envelope; fun_prop) (ae_of_all _ fun t => ?_)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) (half_le_cosh t) 2
  rw [sq_abs] at hsq
  have hlin : 2 * r * cosh (t / 2) - z * cosh (t / 2) ^ 2 ≤ r ^ 2 / z := by
    rw [le_div_iff₀ hz]
    nlinarith only [sq_nonneg (z * cosh (t / 2) - r)]
  rw [envelope, Real.norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp, double_cosh]
  linarith only [hlin, mul_le_mul_of_nonneg_left hsq hz.le]

private lemma bessel_integrable {z : ℝ} (hz : 0 < z) (ν : ℝ) :
    Integrable (fun t : ℝ => exp (-z * cosh t + ν * t)) := by
  refine (envelope_integrable hz |ν|).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, envelope, exp_le_exp]
  have ht := half_le_cosh t
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
  have hν := le_abs_self (ν * t)
  rw [abs_mul] at hν
  linarith only [hz, hν, mul_le_mul_of_nonneg_left ht (abs_nonneg ν)]

private def seriesPart (u : ℂ) (n : ℕ) : ℂ := u ^ n / n.factorial

private lemma sum_seriesPart (u : ℂ) :
    HasSum (seriesPart u) (Complex.exp u) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp u

private lemma sum_norm_seriesPart (u : ℂ) :
    HasSum (fun n => ‖seriesPart u n‖) (exp ‖u‖) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (NormedSpace.expSeries_div_hasSum_exp ‖u‖).congr_fun fun n => ?_
  rw [seriesPart, norm_div, norm_pow, Complex.norm_natCast]

private def transformed (z : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  ((exp (z - z * cosh t) / 2 : ℝ) : ℂ) *
    (Complex.exp (w * ↑(exp (t / 2))) * Complex.exp (-w * ↑(exp (-(t / 2)))))

private def summand (z : ℝ) (w : ℂ) (p : ℕ × ℕ) (t : ℝ) : ℂ :=
  ((exp (z - z * cosh t) / 2 : ℝ) : ℂ) *
    (seriesPart (w * ↑(exp (t / 2))) p.1 * seriesPart (-w * ↑(exp (-(t / 2)))) p.2)

private lemma sum_summand (z : ℝ) (w : ℂ) (t : ℝ) :
    HasSum (fun p => summand z w p t) (transformed z w t) := by
  unfold summand transformed
  refine HasSum.mul_left _ ((sum_seriesPart _).mul (sum_seriesPart _) ?_)
  exact summable_mul_of_summable_norm (sum_norm_seriesPart _).summable
    (sum_norm_seriesPart _).summable

private lemma sum_norm_summand (z : ℝ) (w : ℂ) (t : ℝ) :
    HasSum (fun p => ‖summand z w p t‖) (envelope z ‖w‖ t / 2) := by
  let u : ℂ := w * ↑(exp (t / 2))
  let v : ℂ := -w * ↑(exp (-(t / 2)))
  have hu := sum_norm_seriesPart u
  have hv := sum_norm_seriesPart v
  have h := (hu.mul hv (hu.summable.mul_of_nonneg hv.summable
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))).mul_left (exp (z - z * cosh t) / 2)
  have he : envelope z ‖w‖ t / 2 =
      exp (z - z * cosh t) / 2 * (exp ‖u‖ * exp ‖v‖) := by
    simp only [u, v, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le]
    rw [envelope, exp_add, ← exp_add (‖w‖ * _), cosh_eq (t / 2)]
    rw [show 2 * ‖w‖ * ((exp (t / 2) + exp (-(t / 2))) / 2) =
        ‖w‖ * exp (t / 2) + ‖w‖ * exp (-(t / 2)) by ring]
    ring
  rw [he]
  refine h.congr_fun fun p => ?_
  rw [summand, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma seriesPart_mul_exp (w : ℂ) (y : ℝ) (n : ℕ) :
    seriesPart (w * ↑(exp y)) n = w ^ n / n.factorial * ↑(exp (n * y)) := by
  rw [seriesPart, mul_pow, Real.exp_nat_mul, Complex.ofReal_pow]
  ring

private lemma integral_summand (z : ℝ) (w : ℂ) (p : ℕ × ℕ) :
    (∫ t, summand z w p t) = besselTerm z w p := by
  let ν := ((p.1 : ℝ) - p.2) / 2
  let C := (exp z : ℂ) * (w ^ p.1 / p.1.factorial * ((-w) ^ p.2 / p.2.factorial))
  have he (t : ℝ) : summand z w p t =
      C / 2 * (exp (-z * cosh t + ν * t) : ℂ) := by
    have harg : -z * cosh t + ν * t =
        -z * cosh t + ((p.1 : ℝ) * (t / 2) + p.2 * (-(t / 2))) := by
      dsimp [ν]
      ring
    rw [summand, seriesPart_mul_exp, seriesPart_mul_exp, harg,
      show z - z * cosh t = z + -z * cosh t by ring]
    dsimp [C]
    simp only [Real.exp_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_complex_ofReal, besselTerm, besselK, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  dsimp [C, ν]
  ring

private lemma bessel_series {z : ℝ} (hz : 0 < z) (w : ℂ) :
    HasSum (besselTerm z w) (∫ t, transformed z w t) := by
  have hi : Integrable (fun t => ∑' p, ‖summand z w p t‖) := by
    refine ((envelope_integrable hz ‖w‖).div_const 2).congr (ae_of_all _ fun t => ?_)
    exact (sum_norm_summand z w t).tsum_eq.symm
  have h := hasSum_integral_of_dominated_convergence (F := summand z w)
    (f := transformed z w) (fun p t => ‖summand z w p t‖)
    (fun p => by unfold summand seriesPart; fun_prop)
    (fun _ => ae_of_all _ fun _ => le_rfl)
    (ae_of_all _ fun t => (sum_norm_summand z w t).summable)
    hi (ae_of_all _ (sum_summand z w))
  exact h.congr_fun fun p => (integral_summand z w p).symm

/- a 可以为负，故保留换元公式中导数的绝对值。 -/
private lemma cancel_jacobian {a : ℝ} (ha : a ≠ 0) (y : ℝ) :
    |a * (cosh y * (1 / 2))| * (√((a * sinh y) ^ 2 + a ^ 2))⁻¹ = 1 / 2 := by
  have h : (a * sinh y) ^ 2 + a ^ 2 = (a * cosh y) ^ 2 := by
    rw [mul_pow, mul_pow, cosh_sq]
    ring
  rw [h, sqrt_sq_eq_abs, ← mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    mul_right_comm, mul_inv_cancel₀ (abs_ne_zero.mpr (mul_ne_zero ha (cosh_pos _).ne')), one_mul]

private lemma transformed_eq {a : ℝ} (ha : a ≠ 0) (b t : ℝ) :
    |a * (cosh (t / 2) * (1 / 2))| • integrand a b (a * sinh (t / 2)) =
      transformed (a ^ 2 / 4) (Complex.I * (a : ℂ) * b / 2) t := by
  have hg : -((a * sinh (t / 2)) ^ 2) / 2 = a ^ 2 / 4 - a ^ 2 / 4 * cosh t := by
    rw [mul_pow, sinh_sq, double_cosh t]
    ring
  have hp : Complex.I * (↑(a * sinh (t / 2) * b) : ℂ) =
      Complex.I * (a : ℂ) * b / 2 * ↑(exp (t / 2)) +
      -(Complex.I * (a : ℂ) * b / 2) * ↑(exp (-(t / 2))) := by
    rw [sinh_eq]
    push_cast
    ring
  rw [integrand, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    cancel_jacobian ha, hg, Complex.exp_add, ← Complex.ofReal_exp, hp, Complex.exp_add,
    transformed, ← mul_assoc, ← Complex.ofReal_mul, one_div_mul_eq_div]

private lemma integral_transform {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (∫ x, integrand a b x) =
      ∫ t, transformed (a ^ 2 / 4) (Complex.I * (a : ℂ) * b / 2) t := by
  let f (t : ℝ) := a * sinh (t / 2)
  let f' (t : ℝ) := a * (cosh (t / 2) * (1 / 2))
  have hd (t : ℝ) : HasDerivAt f (f' t) t :=
    (((hasDerivAt_id' t).div_const 2).sinh).const_mul a
  have hinj : Function.Injective f := by
    intro t u h
    exact (div_left_inj' (by norm_num : (2 : ℝ) ≠ 0)).mp
      (sinh_injective (mul_left_cancel₀ ha h))
  have hsur : Function.Surjective f := by
    intro x
    refine ⟨2 * arsinh (x / a), ?_⟩
    unfold f
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), sinh_arsinh, mul_div_cancel₀ _ ha]
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (hd t).hasDerivWithinAt) hinj.injOn (integrand a b)
  rw [Set.image_univ, hsur.range_eq, setIntegral_univ, setIntegral_univ] at h
  exact h.trans (integral_congr_ae (ae_of_all _ (transformed_eq ha b)))

private lemma bessel_zero (z : ℝ) :
    HasSum (besselTerm z 0) (↑(exp z * besselK 0 z) : ℂ) := by
  have h : ∀ p : ℕ × ℕ, p ≠ (0, 0) → besselTerm z 0 p = 0 := by
    rintro ⟨m, n⟩ hp
    by_cases hm : m = 0
    · subst m
      have hn : n ≠ 0 := by simpa using hp
      simp [besselTerm, zero_pow hn]
    · simp [besselTerm, zero_pow hm]
  simpa [besselTerm] using hasSum_single (0, 0) h

theorem OMA.solution : type_of% @OMA.S_mo_89325_c2.main := by
  intro a b
  refine ⟨integrable_iff a b, fun ha => ?_⟩
  have hz : 0 < a ^ 2 / 4 := by positivity
  have hs := bessel_series hz (Complex.I * (a : ℂ) * b / 2)
  rw [← integral_transform ha b] at hs
  refine ⟨bessel_integrable hz, summable_norm_iff.mpr hs.summable, hs, ?_⟩
  intro hb
  subst b
  simp only [Complex.ofReal_zero, mul_zero, zero_div] at hs
  exact hs.unique (bessel_zero _)

end
