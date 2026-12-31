import OMAStatements.S_mo_81842_c2
open MeasureTheory Set OMA.S_mo_81842_c2

private lemma measV : Measurable potential := by
  exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
    measurable_const measurable_const

private lemma boundedV (x : ℝ) : potential x ∈ Icc (0 : ℝ) 1 := by
  unfold potential
  split <;> simp

private lemma intV {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) : Integrable (fun a => potential (f a)) μ := by
  apply Integrable.of_bound (measV.comp hf).aestronglyMeasurable 1
  exact Filter.Eventually.of_forall fun a => by
    rw [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (boundedV _).1]
    exact (boundedV _).2

private lemma mass {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {t : ℝ} {Z : ℝ → Ω → ℝ} (ht : 0 < t) (h : Bridge P t Z)
    (s : ℝ) (hs : s ∈ Icc 0 t) (hsmall : s ≤ 1 / 8)
    (b : ℝ) (hb : |b| ≤ 1 / 4) :
    1 / 2 ≤ ∫ ω, potential (Z s ω + b) ∂P := by
  have mz : Measurable (Z s) := h.joint.comp (measurable_const.prodMk measurable_id)
  have cmp : (fun ω => 1 - 2 * Z s ω ^ 2) ≤ fun ω => potential (Z s ω + b) := by
    intro ω
    dsimp only
    unfold potential
    split
    · nlinarith [sq_nonneg (Z s ω)]
    · rename_i hn
      have hz : 3 / 4 ≤ |Z s ω| := by linarith [abs_add_le (Z s ω) b]
      nlinarith [sq_abs (Z s ω)]
  have hi := integral_mono ((integrable_const (1 : ℝ)).sub
    ((h.second s hs).const_mul 2)) (intV (mz.add measurable_const)) cmp
  have hv := h.covariance s hs s hs
  simp only [min_self, ← pow_two] at hv
  simp only [Pi.add_apply, Pi.sub_apply, integral_sub (integrable_const _) ((h.second s hs).const_mul 2),
    integral_const_mul, hv, integral_const, probReal_univ, one_smul] at hi
  linarith [div_nonneg (sq_nonneg s) ht.le]

private lemma damping (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (ha1 : a ≤ 1) :
    Real.exp (-b) ≤ 1 - (1 / 2) * a := by
  refine (Real.exp_le_exp.mpr (neg_le_neg hab)).trans ?_
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp a)
    (show 0 ≤ 1 - (1 / 2) * a by linarith)
  nlinarith [mul_nonneg ha (sub_nonneg.mpr ha1)]

private lemma occupation {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Ω → ℝ → ℝ) (mf : Measurable (Function.uncurry F))
    (d t : ℝ) (hd : 0 < d) (hd1 : d ≤ 1) (hdt : d ≤ t)
    (hm : ∀ s ∈ Icc 0 d, 1 / 2 ≤ ∫ ω, potential (F ω s) ∂P) :
    (∫ ω, Real.exp (-(∫ s in Icc 0 t, potential (F ω s))) ∂P) ≤ 1 - d / 4 := by
  let A (r : ℝ) (ω : Ω) := ∫ s in Icc 0 r, potential (F ω s)
  have prod (r : ℝ) : Integrable (Function.uncurry (fun ω s => potential (F ω s)))
      (P.prod (volume.restrict (Icc 0 r))) := intV mf
  have ia (r : ℝ) : Integrable (A r) P := (prod r).integral_prod_left
  have nn (r : ℝ) (ω : Ω) : 0 ≤ A r ω := integral_nonneg fun _ => (boundedV _).1
  have slice (ω : Ω) (r : ℝ) : IntegrableOn (fun s => potential (F ω s)) (Icc 0 r) :=
    intV (show Measurable (F ω) from mf.comp (measurable_const.prodMk measurable_id))
  have lower : d / 2 ≤ ∫ ω, A d ω ∂P := by
    unfold A
    rw [integral_integral_swap (prod d)]
    have hi := integral_mono_ae (integrable_const (μ := volume.restrict (Icc 0 d)) (1 / 2 : ℝ))
      (prod d).integral_prod_right ((ae_restrict_mem measurableSet_Icc).mono hm)
    rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hd.le, smul_eq_mul] at hi
    exact (show d / 2 = d * (1 / 2) by ring).le.trans hi
  have ie : Integrable (fun ω => Real.exp (-A t ω)) P := by
    apply Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (ia t).aestronglyMeasurable.neg) 1
    exact Filter.Eventually.of_forall fun ω => by
      simp only [Pi.neg_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (nn t ω))
  have cmp : (fun ω => Real.exp (-A t ω)) ≤ fun ω => 1 - (1 / 2) * A d ω := by
    intro ω
    apply damping _ _ (nn d ω)
    · exact setIntegral_mono_set (slice ω t)
        (Filter.Eventually.of_forall fun _ => (boundedV _).1)
        (Filter.Eventually.of_forall fun _ hs => ⟨hs.1, hs.2.trans hdt⟩)
    · have hi := integral_mono (slice ω d) (integrable_const (1 : ℝ))
        (fun _ => (boundedV _).2)
      rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hd.le,
        smul_eq_mul, mul_one] at hi
      exact hi.trans hd1
  have hi := integral_mono ie ((integrable_const (1 : ℝ)).sub ((ia d).const_mul (1 / 2))) cmp
  simp only [Pi.sub_apply, integral_sub (integrable_const _) ((ia d).const_mul (1 / 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hi
  exact hi.trans (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_81842_c2.main := by
  intro Ω _ P _ t x Z ht h
  let d := min (1 / 8 : ℝ) (t / (4 * (|x| + 1)))
  have hd : 0 < d := by unfold d; positivity
  have hsmall : d ≤ 1 / 8 := min_le_left _ _
  have hx := abs_nonneg x
  have hmul : d * (4 * (|x| + 1)) ≤ t :=
    (le_div_iff₀ (by positivity : 0 < 4 * (|x| + 1))).mp (min_le_right _ _)
  have hdt : d ≤ t := by nlinarith [mul_nonneg hd.le hx]
  let F (ω : Ω) (s : ℝ) := Z s ω + s * x / t
  have mf : Measurable (Function.uncurry F) := by
    have mz : Measurable (fun p : Ω × ℝ => Z p.2 p.1) :=
      h.joint.comp (measurable_snd.prodMk measurable_fst)
    exact mz.add ((measurable_snd.mul measurable_const).div_const t)
  have bound := occupation P F mf d t hd (by linarith) hdt (by
    intro s hs
    apply mass ht h s ⟨hs.1, hs.2.trans hdt⟩ (hs.2.trans hsmall)
    rw [abs_div, abs_mul, abs_of_nonneg hs.1, abs_of_pos ht, div_le_iff₀ ht]
    nlinarith [mul_le_mul_of_nonneg_right hs.2 hx])
  have hp : 0 < heat t (-x) := by unfold heat; positivity
  constructor
  · simp only [kernel, zero_sub, add_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left bound hp.le
  · exact mul_lt_of_lt_one_right hp (show 1 - d / 4 < 1 by linarith)
