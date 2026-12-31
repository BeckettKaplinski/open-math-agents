import OMAStatements.S_mo_481113_c2

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace KLRotation

/- 非常值解析函数的临界点离散。在每个正则点附近，对局部逆函数
   应用可微映射保持零测集的定理，再取可数子覆盖。 -/
private theorem analytic_null {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hd : ¬ EqOn (deriv f) 0 univ) {A : Set ℝ} (hA : volume A = 0) :
    ∀ᵐ u ∂volume, f u ∉ A := by
  let D := {u | deriv f u = 0}
  have hD : Dᶜ ∈ codiscrete ℝ :=
    (hf.deriv.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left hd
  have hDn : volume D = 0 :=
    (IsLindelof.of_coe.countable_of_isDiscrete (compl_mem_codiscrete_iff.mp hD).2).measure_zero _
  let S := (f ⁻¹' A) \ D
  have loc : ∀ x ∈ S, ∃ U ∈ 𝓝[S] x, volume U = 0 := by
    intro x hx
    have hx' : deriv f x ≠ 0 := hx.2
    have hfx := hf x (mem_univ x)
    let g := hfx.hasStrictDerivAt.localInverse f (deriv f x) x hx'
    have hg : AnalyticAt ℝ g (f x) := hfx.analyticAt_localInverse hx'
    let B := A ∩ {y | AnalyticAt ℝ g y}
    have hgB : DifferentiableOn ℝ g B :=
      fun _ hy => (AnalyticAt.differentiableAt hy.2).differentiableWithinAt
    refine ⟨g '' B, ?_, addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume hgB (measure_mono_null inter_subset_left hA)⟩
    have hinv : ∀ᶠ u in 𝓝 x, g (f u) = u := hfx.hasStrictDerivAt.eventually_left_inverse hx'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hinv,
      mem_nhdsWithin_of_mem_nhds (hfx.continuousAt.eventually hg.eventually_analyticAt)]
      with u hu hgu hgu'
    exact ⟨f u, ⟨hu.1, hgu'⟩, hgu⟩
  choose! U hU hnull using loc
  obtain ⟨s, hs, hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  have hS : volume S = 0 := measure_mono_null hcov
    ((measure_biUnion_null_iff hc).mpr fun x hx => hnull x (hs hx))
  filter_upwards [compl_mem_ae_iff.mpr hDn, compl_mem_ae_iff.mpr hS] with x hx hxS
  exact fun h => hxS ⟨h, hx⟩

private theorem angle_null {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0))
    {A : Set ℝ} (hA : volume A = 0) :
    ∀ᵐ u ∂volume, Real.cos u * a + Real.sin u * b ∉ A := by
  let f := fun u : ℝ => Real.cos u * a + Real.sin u * b
  have hf : AnalyticOnNhd ℝ f univ := by
    intro u _
    exact (Real.analyticAt_cos.mul analyticAt_const).add (Real.analyticAt_sin.mul analyticAt_const)
  refine analytic_null hf ?_ hA
  intro h
  have d (u : ℝ) : deriv f u = -Real.sin u * a + Real.cos u * b :=
    (((Real.hasDerivAt_cos u).mul_const a).add ((Real.hasDerivAt_sin u).mul_const b)).deriv
  apply hab
  constructor
  · simpa [d, Real.sin_pi_div_two, Real.cos_pi_div_two] using h (mem_univ (Real.pi / 2))
  · simpa [d] using h (mem_univ (0 : ℝ))

/- 旋转两份独立样本。对几乎所有角度，落入固定零测集的样本对只能
   来自两个零值。因此任意零测集的概率至多为零点质量的平方。 -/
private theorem rot_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    {A : Set ℝ} (hm : MeasurableSet A) (hn : volume A = 0)
    (hr : Tendsto (fun u : ℝ => (P.prod P) {p |
        Real.cos u * Y p.1 + Real.sin u * Y p.2 ∈ A}) (𝓝 0) (𝓝 (P (Y ⁻¹' A)))) :
    P (Y ⁻¹' A) ≤ P {ω | Y ω = 0} * P {ω | Y ω = 0} := by
  let Z := {ω | Y ω = 0}
  let F := fun (p : Ω × Ω) (u : ℝ) => Real.cos u * Y p.1 + Real.sin u * Y p.2
  have hZ : MeasurableSet Z := measurableSet_eq_fun hY measurable_const
  have hF : Measurable (fun z : (Ω × Ω) × ℝ => F z.1 z.2) := by
    unfold F
    fun_prop
  have good : ∀ᵐ u ∂volume, ∀ᵐ p ∂P.prod P, F p u ∉ A ∨ p ∈ Z ×ˢ Z := by
    apply (Measure.ae_ae_comm (p := fun p u => F p u ∉ A ∨ p ∈ Z ×ˢ Z)
      ((hm.preimage hF).compl.union ((hZ.prod hZ).preimage measurable_fst))).mp
    apply ae_of_all
    intro p
    by_cases hp : p ∈ Z ×ˢ Z
    · exact Eventually.of_forall fun _ => Or.inr hp
    · exact (angle_null (a := Y p.1) (b := Y p.2) hp hn).mono fun _ h => Or.inl h
  apply le_of_tendsto_of_frequently hr
  apply (mem_closure_iff_frequently.mp (Measure.dense_of_ae good 0)).mono
  intro u hu
  rw [← Measure.prod_prod]
  apply measure_mono_ae
  change ∀ᵐ p ∂P.prod P, F p u ∉ A ∨ p ∈ Z ×ˢ Z at hu
  exact hu.mono fun _ hp hpu => hp.resolve_left (not_not.mpr hpu)

private theorem rot_ac {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hr : ∀ A : Set ℝ, MeasurableSet A →
      Tendsto (fun u : ℝ => (P.prod P) {p |
        Real.cos u * Y p.1 + Real.sin u * Y p.2 ∈ A}) (𝓝 0) (𝓝 (P (Y ⁻¹' A))))
    (hpos : 0 < ∫ ω, (Y ω)^2 ∂P) : P.map Y ≪ volume := by
  let Z := {ω | Y ω = 0}
  have hz : P Z = 0 := by
    by_contra h
    have hle : P Z ≤ P Z * P Z :=
      rot_bound hY (measurableSet_singleton 0) (measure_singleton 0)
        (hr _ (measurableSet_singleton 0))
    have he : P Z = 1 := (ENNReal.mul_eq_left h (measure_ne_top _ _)).mp
      (le_antisymm (mul_le_of_le_one_right (by simp) prob_le_one) hle)
    have hae : ∀ᵐ ω ∂P, Y ω = 0 :=
      (mem_ae_iff_prob_eq_one (measurableSet_eq_fun hY measurable_const)).mpr he
    have heq : (∫ ω, (Y ω)^2 ∂P) = ∫ _ : Ω, (0 : ℝ) ∂P :=
      integral_congr_ae (hae.mono fun ω hω => by simp [hω])
    simp [heq] at hpos
  refine Measure.AbsolutelyContinuous.mk ?_
  intro A hm hn
  rw [Measure.map_apply hY hm]
  have hle : P (Y ⁻¹' A) ≤ P Z * P Z := rot_bound hY hm hn (hr A hm)
  simpa [hz] using hle

variable {T Ω : Type} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)] [MeasurableSpace Ω]
    {μ : Measure T} [IsFiniteMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → C(T, ℝ)} {φ : T → ℝ}

private theorem projection_measurable (μ : Measure T) [IsFiniteMeasure μ] (hφ : Continuous φ) :
    Measurable (fun f : C(T, ℝ) => ∫ t, f t * φ t ∂μ) := by
  have hc : Continuous (fun z : C(T, ℝ) × T => z.1 z.2 * φ z.2) :=
    continuous_eval.mul (hφ.comp continuous_snd)
  exact hc.measurable.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)] in
private theorem projection_mix (μ : Measure T) [IsFiniteMeasure μ] (hφ : Continuous φ)
    (f g : C(T, ℝ)) (a b : ℝ) :
    (∫ t, (a • f + b • g) t * φ t ∂μ) =
      a * (∫ t, f t * φ t ∂μ) + b * (∫ t, g t * φ t ∂μ) := by
  have hi (u : C(T, ℝ)) : Integrable (fun t => u t * φ t) μ :=
    (u.continuous.mul hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, add_mul, mul_assoc]
  rw [integral_add ((hi f).const_mul a) ((hi g).const_mul b),
    integral_const_mul, integral_const_mul]

/- 将路径减去沿单位向量 φ 的投影，用残差平方的积分非负性控制系数。 -/
omit [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)] in
private theorem projection_sq_le (hφ : Continuous φ) (hnorm : (∫ t, (φ t)^2 ∂μ) = 1)
    (f : C(T, ℝ)) :
    (∫ t, f t * φ t ∂μ)^2 ≤ ∫ t, (f t)^2 ∂μ := by
  let c := ∫ t, f t * φ t ∂μ
  have hi (g : T → ℝ) (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i1 := hi (fun t => (f t)^2) (f.continuous.pow 2)
  have i2 : Integrable (fun t => 2 * c * (f t * φ t)) μ :=
    (hi _ (f.continuous.mul hφ)).const_mul (2 * c)
  have i3 : Integrable (fun t => c^2 * (φ t)^2) μ := (hi _ (hφ.pow 2)).const_mul (c^2)
  have i12 : Integrable (fun t => (f t)^2 - (2 * c) * (f t * φ t)) μ := i1.sub i2
  have h : 0 ≤ ∫ t, ((f t)^2 - (2 * c) * (f t * φ t)) + c^2 * (φ t)^2 ∂μ := by
    apply integral_nonneg
    intro t
    change 0 ≤ (f t)^2 - (2 * c) * (f t * φ t) + c^2 * (φ t)^2
    nlinarith only [sq_nonneg (f t - c * φ t)]
  rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul,
    integral_const_mul, hnorm] at h
  change 0 ≤ (∫ t, (f t)^2 ∂μ) - (2 * c) * c + c^2 * 1 at h
  change c^2 ≤ _
  nlinarith

private theorem joint_L2 (hX : Measurable X) (h2 : ∀ t, MemLp (fun ω => X ω t) 2 P)
    (hfin : Integrable (fun t => ∫ ω, (X ω t)^2 ∂P) μ) :
    MemLp (fun z : Ω × T => X z.1 z.2) 2 (P.prod μ) := by
  have hcont : Continuous (fun z : C(T, ℝ) × T => z.1 z.2) := continuous_eval
  have hm : Measurable (fun z : Ω × T => X z.1 z.2) :=
    hcont.measurable.comp ((hX.comp measurable_fst).prodMk measurable_snd)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  refine (integrable_prod_iff' (hm.pow_const 2).aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun t => (h2 t).integrable_sq), ?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hfin

/- 两次应用同一 Fubini 恒等式，分别取 Z 为点值和系数本身。 -/
omit [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)] in
private theorem projection_pair (hφ : Continuous φ)
    (hj : MemLp (fun z : Ω × T => X z.1 z.2) 2 (P.prod μ))
    {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    (∫ ω, (∫ t, X ω t * φ t ∂μ) * Z ω ∂P) =
      ∫ t, (∫ ω, X ω t * Z ω ∂P) * φ t ∂μ := by
  have hb : MemLp φ ∞ μ :=
    hφ.memLp_top_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) μ
  have hw : MemLp (fun z : Ω × T => X z.1 z.2 * φ z.2) 2 (P.prod μ) :=
    (hb.comp_snd P).mul' hj
  have hi : Integrable (Function.uncurry fun ω t => (X ω t * φ t) * Z ω) (P.prod μ) :=
    hw.integrable_mul (hZ.comp_fst μ)
  calc
    _ = ∫ ω, ∫ t, X ω t * φ t * Z ω ∂μ ∂P := by simp_rw [integral_mul_const]
    _ = ∫ t, ∫ ω, X ω t * φ t * Z ω ∂P ∂μ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      simp only [mul_right_comm _ (φ t) _, integral_mul_const]

private theorem moments (hX : Measurable X) (h2 : ∀ t, MemLp (fun ω => X ω t) 2 P)
    (hfin : Integrable (fun t => ∫ ω, (X ω t)^2 ∂P) μ)
    (hmean : ∀ t, (∫ ω, X ω t ∂P) = 0) {l : ℝ}
    (hφ : Continuous φ) (hnorm : (∫ t, (φ t)^2 ∂μ) = 1)
    (heig : ∀ᵐ t ∂μ, (∫ s, ProbabilityTheory.covariance (fun ω => X ω s)
      (fun ω => X ω t) P * φ s ∂μ) = l * φ t) :
    let ξ := fun ω => ∫ t, X ω t * φ t ∂μ
    MemLp ξ 2 P ∧ (∫ ω, ξ ω ∂P) = 0 ∧ (∫ ω, (ξ ω)^2 ∂P) = l := by
  intro ξ
  have hj := joint_L2 hX h2 hfin
  have hm : Measurable ξ := (projection_measurable μ hφ).comp hX
  have hξ : MemLp ξ 2 P := by
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
    refine hj.integrable_sq.integral_prod_left.mono_nonneg
      (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun _ => sq_nonneg _) ?_
    exact ae_of_all _ fun ω => projection_sq_le hφ hnorm (X ω)
  refine ⟨hξ, ?_, ?_⟩
  · have h := projection_pair hφ hj (memLp_const (μ := P) (p := 2) (1 : ℝ))
    simpa only [mul_one, hmean, zero_mul, integral_zero] using h
  have cross : ∀ᵐ t ∂μ, (∫ ω, ξ ω * X ω t ∂P) = l * φ t := by
    filter_upwards [heig] with t ht
    refine (projection_pair hφ hj (h2 t)).trans (Eq.trans ?_ ht)
    simp only [ProbabilityTheory.covariance, hmean, sub_zero]
  calc
    _ = ∫ ω, ξ ω * ξ ω ∂P := by simp only [sq]
    _ = ∫ t, (∫ ω, X ω t * ξ ω ∂P) * φ t ∂μ := projection_pair hφ hj hξ
    _ = ∫ t, l * (φ t)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [cross] with t ht
      simp only [mul_comm (X _ t) (ξ _), ht, sq, mul_assoc]
    _ = l := by rw [integral_const_mul, hnorm, mul_one]

end KLRotation

open KLRotation in
theorem OMA.solution : type_of% @OMA.S_mo_481113_c2.main := by
  intro T Ω _ _ _ _ _ _ _ μ _ P _ X hX h2 hfin hmean φ l hφ hnorm heig ξ
  obtain ⟨hξ, hcenter, hmoment⟩ := moments hX h2 hfin hmean hφ hnorm heig
  have hm : Measurable ξ := (projection_measurable μ hφ).comp hX
  refine ⟨hcenter, hmoment, ?_⟩
  intro hrot
  constructor
  · intro hac
    rw [← hmoment]
    have hn : 0 ≤ᵐ[P] (fun ω => (ξ ω)^2) := ae_of_all _ fun _ => sq_nonneg _
    refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
    intro hz
    have he := (integral_eq_zero_iff_of_nonneg_ae hn hξ.integrable_sq).mp hz.symm
    have hzero : ∀ᵐ ω ∂P, ξ ω = 0 := by
      filter_upwards [he] with ω hω
      exact sq_eq_zero_iff.mp hω
    have hone : P (ξ ⁻¹' {0}) = 1 :=
      (mem_ae_iff_prob_eq_one ((measurableSet_singleton 0).preimage hm)).mp hzero
    have hnull := hac (measure_singleton (μ := volume) (0 : ℝ))
    rw [Measure.map_apply hm (measurableSet_singleton _), hone] at hnull
    exact one_ne_zero hnull
  · intro hl
    apply rot_ac hm _ (hmoment.symm ▸ hl)
    intro A hA
    have hr := hrot _ (hA.preimage (projection_measurable μ hφ))
    simp only [mem_preimage, projection_mix μ hφ] at hr
    exact hr
