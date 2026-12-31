import OMAStatements.S_mo_468571_c2

open Real MeasureTheory ProbabilityTheory OMA.S_mo_468571_c2

private lemma denom {r : ℝ} (hr : 0 < r) (h : r < 1) (z : ℝ) :
    0 < 1 - 2 * r * cos z + r^2 := by
  nlinarith [mul_le_mul_of_nonneg_left (cos_le_one z) hr.le,
    sq_pos_of_pos (sub_pos.mpr h)]

private lemma cosineSum {r : ℝ} (hr : 0 < r) (h : r < 1) (z : ℝ) :
    HasSum (fun n : ℕ => r^n * cos (n * z)) (poissonPart r z) := by
  let C (n : ℕ) := r^n * cos (n * z)
  let S (n : ℕ) := r^n * sin (n * z)
  have g := (hasSum_geometric_of_lt_one hr.le h).summable
  have hc : Summable C := g.of_norm_bounded fun n => by
    dsimp only [C]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr n)]
    exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
  have hs : Summable S := g.of_norm_bounded fun n => by
    dsimp only [S]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr n)]
    exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
  let a := ∑' n, C n
  let b := ∑' n, S n
  have ec : a = 1 + (r * cos z * a - r * sin z * b) := by
    refine hc.tsum_eq_zero_add.trans ?_
    have u : HasSum (fun n => C (n+1)) (r * cos z * a - r * sin z * b) := by
      convert (hc.hasSum.mul_left (r * cos z)).sub (hs.hasSum.mul_left (r * sin z)) using 1 <;> try rfl
      funext n
      simp only [C, S, Nat.cast_add, Nat.cast_one, add_mul, one_mul, cos_add, pow_succ]
      ring
    rw [u.tsum_eq]
    simp [C]
  have es : b = r * sin z * a + r * cos z * b := by
    refine hs.tsum_eq_zero_add.trans ?_
    have u : HasSum (fun n => S (n+1)) (r * sin z * a + r * cos z * b) := by
      convert (hc.hasSum.mul_left (r * sin z)).add (hs.hasSum.mul_left (r * cos z)) using 1 <;> try rfl
      funext n
      simp only [C, S, Nat.cast_add, Nat.cast_one, add_mul, one_mul, sin_add, pow_succ]
      ring
    rw [u.tsum_eq]
    simp [S]
  have e : a = poissonPart r z := by
    apply (eq_div_iff (denom hr h z).ne').2
    linear_combination (1 - r * cos z) * ec - r * sin z * es - r^2 * a * (sin_sq_add_cos_sq z)
  exact e ▸ (show HasSum C a from hc.hasSum)

private lemma expansion {r : ℝ} (hr : 0 < r) (h : r < 1) (x y : ℝ) :
    HasSum (fun n : ℕ => 2 * r^n * sin (n*x) * sin (n*y))
      (poissonPart r (x-y) - poissonPart r (x+y)) := by
  convert (cosineSum hr h (x-y)).sub (cosineSum hr h (x+y)) using 1 <;> try rfl
  funext n
  simp only [mul_sub, mul_add, cos_sub, cos_add]
  ring

private lemma positiveWeight {r x y : ℝ} (hr : 0 < r) (h : r < 1)
    (hx : x ∈ Set.Ioo 0 π) (hy : y ∈ Set.Ioo 0 π) :
    0 ≤ poissonPart r (x-y) - poissonPart r (x+y) := by
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ (denom hr h (x+y)) (denom hr h (x-y))).2
  rw [cos_add, cos_sub]
  have a := sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have b := sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have c : 0 < 1 - r^2 := by nlinarith
  have d : 0 ≤ r * sin x * sin y * (1 - r^2) := by positivity
  linear_combination 2 * d

private lemma integrateSeries {r : ℝ} (hr : 0 < r) (h : r < 1) (x : ℝ)
    {f : ℝ → ℝ} {μ : Measure ℝ} (hf : Integrable f μ) :
    HasSum (fun n : ℕ => 2 * r^n * sin (n*x) * ∫ y, sin (n*y) * f y ∂μ)
      (∫ y, (poissonPart r (x-y) - poissonPart r (x+y)) * f y ∂μ) := by
  let F (n : ℕ) (y : ℝ) := 2 * r^n * sin (n*x) * sin (n*y) * f y
  have g := hasSum_geometric_of_lt_one hr.le h
  have b : Integrable (fun y => ∑' n : ℕ, r^n * (2 * ‖f y‖)) μ := by
    simp_rw [tsum_mul_right, g.tsum_eq]
    exact (hf.norm.const_mul 2).const_mul _
  have lim : ∀ᵐ y ∂μ, HasSum (fun n => F n y)
      ((poissonPart r (x-y) - poissonPart r (x+y)) * f y) :=
    Filter.Eventually.of_forall fun y => (expansion hr h x y).mul_right _
  have m : ∀ n, AEStronglyMeasurable (F n) μ := by
    intro n
    exact (show Continuous (fun y : ℝ => 2 * r^n * sin (n*x) * sin (n*y)) by
      fun_prop).aestronglyMeasurable.mul hf.1
  have bd : ∀ n, ∀ᵐ y ∂μ, ‖F n y‖ ≤ r^n * (2 * ‖f y‖) := by
    intro n
    apply Filter.Eventually.of_forall
    intro y
    simp only [F, norm_mul, Real.norm_eq_abs, abs_of_pos (pow_pos hr n),
      abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    calc
      _ ≤ 2 * r^n * 1 * 1 * |f y| := by
        gcongr <;> apply abs_sin_le_one
      _ = _ := by ring
  have v := hasSum_integral_of_dominated_convergence
    (fun (n : ℕ) y => r^n * (2 * ‖f y‖)) m bd
    (Filter.Eventually.of_forall fun y => g.summable.mul_right _) b lim
  simp only [F, mul_assoc, integral_const_mul] at v
  simpa only [mul_assoc] using v

theorem OMA.solution : type_of% @OMA.S_mo_468571_c2.main := by
  have nz : volume (Set.Ioo (0:ℝ) π) ≠ 0 := by
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr pi_pos).ne'
  refine ⟨cond_isProbabilityMeasure_of_finite nz (by simp [Real.volume_Ioo]), ?_⟩
  intro t x ht hx
  have hr := exp_pos (-t)
  have h : exp (-t) < 1 := exp_lt_one_iff.mpr (by linarith)
  refine ⟨fun y hy => positiveWeight hr h hx hy, ?_⟩
  intro f hf Ω _ P _ Y hY
  have fi := hf.integrable (by norm_num)
  have wc : Continuous (weight t x) := by
    unfold weight poissonPart
    exact (Continuous.div (by fun_prop) (by fun_prop)
      (fun y => (denom hr h (x-y)).ne')).sub
        (Continuous.div (by fun_prop) (by fun_prop) (fun y => (denom hr h (x+y)).ne'))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0:ℝ) π) wc.continuousOn
  have wi : Integrable (fun y => weight t x y * f y) intervalLaw := by
    apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr nz)
    apply fi.bdd_mul (c := M) wc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    exact hM y (Set.Ioo_subset_Icc_self hy)
  refine ⟨(hY.integrable_comp wi.1).mpr wi, ?_⟩
  have eq := integral_map hY.measurable.aemeasurable
    (show AEStronglyMeasurable (fun y => weight t x y * f y) (P.map Y) by
      rw [hY.map_eq]; exact wi.1)
  rw [hY.map_eq] at eq
  rw [← eq, intervalLaw, ProbabilityTheory.cond, integral_smul_measure, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal pi_pos.le, smul_eq_mul]
  convert (integrateSeries hr h x fi).mul_left π⁻¹ using 1 <;> try rfl
  funext n
  unfold halfHeatTerm
  rw [mul_comm (-t), Real.exp_nat_mul]
  ring
