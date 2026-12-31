import OMAStatements.S_mo_460983_c2

/-!
在 (-1,1) 上取 u(x) = 1 - x²，g 在原点从 1 跳到 2。
通量 g u' 在原点连续。对零延拓的解，全空间分布为
  f - 2 δ_{-1} - 4 δ₁，
其中 f 在左、右半区间分别为 2、4，在域外为零。
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
open OMA.S_mo_460983_c2

noncomputable section

namespace IntervalExample

abbrev domain : Set ℝ := Ioo (-1) 1

def profile (x : ℝ) : ℝ := 1 - x ^ 2

lemma smooth_profile : ContDiff ℝ ∞ profile := by
  unfold profile
  fun_prop

lemma deriv_profile (x : ℝ) : deriv profile x = -2 * x := by
  unfold profile
  rw [deriv_const_sub (f := fun y : ℝ ↦ y ^ 2), deriv_pow_field]
  norm_num [neg_mul]

lemma domain_regular : IsC11Domain domain := by
  refine ⟨isOpen_Ioo, isConnected_Ioo (by norm_num), Metric.isBounded_Ioo _ _, ?_⟩
  intro x hx
  rw [domain, frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at hx
  have h₂ : ContDiff ℝ (1 + 1) profile := by unfold profile; fun_prop
  have hp : ContDiff ℝ 1 (fderiv ℝ profile) := h₂.fderiv_right le_rfl
  refine ⟨univ, profile, isOpen_univ, mem_univ _, (smooth_profile.of_le (by simp)).contDiffOn,
    hp.locallyLipschitz.locallyLipschitzOn, ?_, ?_, ?_⟩
  · rcases hx with rfl | hx
    · norm_num [profile]
    · rw [mem_singleton_iff] at hx
      norm_num [hx, profile]
  · intro he
    have h : -2 * x = 0 := by
      rw [← deriv_profile, ← fderiv_apply_one_eq_deriv, he]
      rfl
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> norm_num at h
  · intro y _
    simp only [domain, mem_Ioo, profile]
    constructor
    · rintro ⟨hl, hr⟩
      nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr)]
    · intro h
      constructor <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1)]

def first : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)

lemma symbol_rank : FullRank first := by
  intro ξ hξ
  have hn : ξ 1 ≠ 0 := by
    intro h
    apply hξ
    ext
    exact h
  intro a b hab
  simp only [first, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul] at hab
  exact mul_left_cancel₀ hn hab

def step {Y : Type} (a b : Y) : ℝ → Y :=
  (Iic (0 : ℝ)).piecewise (fun _ ↦ a) (fun _ ↦ b)

lemma step_left {Y : Type} (a b : Y) {x : ℝ} (hx : x ≤ 0) : step a b x = a :=
  by simp [step, Set.piecewise, hx]

lemma step_right {Y : Type} (a b : Y) {x : ℝ} (hx : 0 < x) : step a b x = b :=
  by simp [step, Set.piecewise, not_le.mpr hx]

lemma step_bounded {Y : Type} [NormedAddCommGroup Y] (a b : Y) :
    MemLp (step a b) ∞ (volume.restrict domain) :=
  MemLp.piecewise measurableSet_Iic (memLp_top_const a) (memLp_top_const b)

abbrev scalarId := ContinuousLinearMap.id ℝ ℝ

def coeff : ℝ → ℝ →L[ℝ] ℝ := step scalarId ((2 : ℝ) • scalarId)

lemma coeff_elliptic : Elliptic domain coeff := by
  refine ⟨step_bounded _ _, step scalarId (((2 : ℝ)⁻¹) • scalarId), step_bounded _ _, ?_⟩
  apply Filter.Eventually.of_forall
  intro x
  rcases le_or_gt x 0 with hx | hx
  · simp only [coeff, step_left _ _ hx, scalarId, ContinuousLinearMap.id_apply, Real.inner_apply]
    exact ⟨fun _ _ ↦ trivial, fun w hw ↦ mul_self_pos.mpr hw, fun _ ↦ trivial, fun _ ↦ trivial⟩
  · simp only [coeff, step_right _ _ hx, scalarId, ContinuousLinearMap.id_apply,
      smul_apply, smul_eq_mul, Real.inner_apply]
    refine ⟨fun v w ↦ by ring, fun w hw ↦ ?_, fun w ↦ by ring, fun w ↦ by ring⟩
    rw [mul_assoc]
    exact mul_pos (by norm_num) (mul_self_pos.mpr hw)

lemma finite_domain : IsFiniteMeasure (volume.restrict domain) := by
  rw [isFiniteMeasure_restrict, domain, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

lemma square_integrable {Y : Type} [NormedAddCommGroup Y] {p : ℝ → Y} (hp : Continuous p) :
    MemLp p 2 (volume.restrict domain) := by
  let _ := finite_domain
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hp.continuousOn
  apply MemLp.of_bound hp.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))]
    with x hx using hC x (Ioo_subset_Icc_self hx)

lemma by_parts (u ψ : ℝ → ℝ) (hu : ContDiff ℝ ∞ u) (hψ : ContDiff ℝ ∞ ψ) (a b : ℝ) :
    (∫ x in a..b, u x * deriv ψ x) =
      u b * ψ b - u a * ψ a - ∫ x in a..b, deriv u x * ψ x := by
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ (hu.differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ (hψ.differentiable (by simp) x).hasDerivAt)
    ((hu.continuous_deriv (by simp)).intervalIntegrable _ _)
    ((hψ.continuous_deriv (by simp)).intervalIntegrable _ _)

lemma zero_trace : ZeroTraceH1 domain profile (fderiv ℝ profile) := by
  refine ⟨square_integrable smooth_profile.continuous,
    square_integrable (smooth_profile.continuous_fderiv (by simp)), ?_⟩
  intro v ψ hψ _
  have hi := by_parts profile ψ smooth_profile hψ (-1) 1
  have hl : profile (-1) = 0 := by norm_num [profile]
  have hr : profile 1 = 0 := by norm_num [profile]
  simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo, hl, hr, zero_mul, sub_zero, zero_sub] at hi
  simp only [domain, fderiv_eq_smul_deriv, smul_eq_mul]
  simp_rw [show ∀ x, v * deriv ψ x * profile x = v * (profile x * deriv ψ x) from
    fun x ↦ by ring, show ∀ x, ψ x * (v * deriv profile x) = v * (deriv profile x * ψ x) from
    fun x ↦ by ring]
  rw [integral_const_mul, integral_const_mul, hi, mul_neg]

def density : ℝ → ℝ := step 2 4

def load : ℝ → ℝ := domain.indicator density

lemma load_mem : MemLp load 2 volume := by
  let _ := finite_domain
  rw [load, memLp_indicator_iff_restrict measurableSet_Ioo]
  exact (step_bounded (2 : ℝ) 4).mono_exponent le_top

lemma split_integral (p l r : ℝ → ℝ) (hl : Continuous l) (hr : Continuous r)
    (pl : ∀ x ≤ 0, p x = l x) (pr : ∀ x > 0, p x = r x) :
    (∫ x in domain, p x) = (∫ x in (-1 : ℝ)..0, l x) + ∫ x in (0 : ℝ)..1, r x := by
  have left : EqOn p l (Ioc (-1 : ℝ) 0) := fun x hx ↦ pl x hx.2
  have right : EqOn p r (Ioc (0 : ℝ) 1) := fun x hx ↦ pr x hx.1
  have h₁ : (-1 : ℝ) ≤ 0 := by norm_num
  have h₂ : (0 : ℝ) ≤ 1 := by norm_num
  rw [domain, ← integral_Ioc_eq_integral_Ioo, ← Ioc_union_Ioc_eq_Ioc h₁ h₂,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hl.integrableOn_Ioc.congr_fun left.symm measurableSet_Ioc)
      (hr.integrableOn_Ioc.congr_fun right.symm measurableSet_Ioc),
    setIntegral_congr_fun measurableSet_Ioc left, setIntegral_congr_fun measurableSet_Ioc right,
    intervalIntegral.integral_of_le h₁, intervalIntegral.integral_of_le h₂]

lemma flux_integral (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (c a b : ℝ) :
    (∫ x in a..b, c * x * deriv ψ x) = c * b * ψ b - c * a * ψ a - c * ∫ x in a..b, ψ x := by
  have h := by_parts (fun x ↦ c * x) ψ (by fun_prop) hψ a b
  have hd (x : ℝ) : deriv (fun y ↦ c * y) x = c := by
    simp
  simp only [hd, intervalIntegral.integral_const_mul] at h
  exact h

lemma boundary_formula (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    action domain first coeff (fderiv ℝ profile) ψ =
      (∫ x in domain, ψ x * density x) - 2 * ψ (-1) - 4 * ψ 1 := by
  have hc := hψ.continuous_deriv (by simp)
  unfold action
  rw [split_integral _ (fun x ↦ -2 * x * deriv ψ x) (fun x ↦ -4 * x * deriv ψ x)
        (by fun_prop) (by fun_prop) (by
          intro x hx
          simp [coeff, step_left _ _ hx, first, scalarId, deriv_profile]
          ring) (by
          intro x hx
          simp [coeff, step_right _ _ hx, first, scalarId, deriv_profile]
          ring),
      split_integral (fun x ↦ ψ x * density x) (fun x ↦ 2 * ψ x) (fun x ↦ 4 * ψ x)
        (continuous_const.mul hψ.continuous) (continuous_const.mul hψ.continuous)
        (fun x hx ↦ by simp [density, step_left _ _ hx, mul_comm])
        (fun x hx ↦ by simp [density, step_right _ _ hx, mul_comm]),
      flux_integral ψ hψ, flux_integral ψ hψ,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

lemma vanishes {ψ : ℝ → ℝ} {U : Set ℝ} (hs : tsupport ψ ⊆ U) {x : ℝ} (hx : x ∉ U) :
    ψ x = 0 := by
  by_contra h
  exact hx (hs (subset_tsupport ψ h))

lemma dirichlet : DirichletSolution domain first coeff (load_mem.toLp load)
    profile (fderiv ℝ profile) := by
  refine ⟨zero_trace, ?_⟩
  intro ψ hψ _ hs
  have hl : ψ (-1) = 0 := vanishes hs (by simp [domain])
  have hr : ψ 1 = 0 := vanishes hs (by simp [domain])
  rw [boundary_formula ψ hψ, hl, hr, mul_zero, mul_zero, sub_zero, sub_zero]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae load_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
    with x h hx
  rw [Real.inner_apply, h, load, indicator_of_mem hx]

lemma load_pairing (ψ : ℝ → ℝ) :
    (∫ x, ψ x * load x) = ∫ x in domain, ψ x * density x := by
  rw [← integral_indicator (show MeasurableSet domain from measurableSet_Ioo)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ domain <;> simp [load, hx]

/-- 在去掉两个端点的开集上应用变分基本引理。端点零测，
故任一局部可积的表示函数都必须几乎处处等于 load。 -/
lemma forced_density (H : ℝ → ℝ) (hH : LocallyIntegrable H volume)
    (he : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      action domain first coeff (fderiv ℝ profile) ψ = ∫ x, ψ x * H x) :
    H =ᵐ[volume] load := by
  let U : Set ℝ := {(-1 : ℝ), 1}ᶜ
  have ho : IsOpen U := ((Set.finite_singleton (1 : ℝ)).insert (-1)).isClosed.isOpen_compl
  have hf := load_mem.locallyIntegrable (by norm_num)
  have hz : ∀ᵐ x ∂volume, x ∈ U → (H - load) x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hH.sub hf).locallyIntegrableOn U)
    intro ψ hψ hc hs
    have hl : ψ (-1) = 0 := vanishes hs (by simp [U])
    have hr : ψ 1 = 0 := vanishes hs (by simp [U])
    have h := he ψ hψ hc
    rw [boundary_formula ψ hψ, hl, hr, mul_zero, mul_zero, sub_zero, sub_zero,
      ← load_pairing ψ] at h
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (hH.integrable_smul_left_of_hasCompactSupport hψ.continuous hc)
      (hf.integrable_smul_left_of_hasCompactSupport hψ.continuous hc)]
    simp only [smul_eq_mul, h, sub_self]
  filter_upwards [hz, volume.ae_ne (-1 : ℝ), volume.ae_ne (1 : ℝ)] with x hx hl hr
  exact sub_eq_zero.mp (hx (by simp [U, hl, hr]))

/-- 在右端点附近取值为 1 的光滑测试函数检出非零边界项。 -/
lemma no_representation (H : ℝ → ℝ) (hH : LocallyIntegrable H volume)
    (he : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      action domain first coeff (fderiv ℝ profile) ψ = ∫ x, ψ x * H x) : False := by
  have hforced := forced_density H hH he
  let ψ : ContDiffBump (1 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hl : ψ (-1) = 0 := ψ.zero_of_le_dist (by norm_num [ψ, Real.dist_eq])
  have hr : ψ 1 = 1 := ψ.eventuallyEq_one.eq_of_nhds
  have hh : (∫ x, ψ x * H x) = ∫ x, ψ x * load x := by
    apply integral_congr_ae
    filter_upwards [hforced] with x hx using congrArg (ψ x * ·) hx
  have h := he ψ ψ.contDiff ψ.hasCompactSupport
  rw [boundary_formula ψ ψ.contDiff, hh, load_pairing, hl, hr] at h
  linarith

end IntervalExample

open IntervalExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460983_c2.main) := by
  intro h
  obtain ⟨T, _, _, _, hT⟩ :=
    h ℝ ℝ ℝ domain first coeff domain_regular symbol_rank coeff_elliptic
  let f := load_mem.toLp load
  apply no_representation (T f) ((Lp.memLp (T f)).locallyIntegrable (by norm_num))
  intro ψ hψ hc
  simpa only [Real.inner_apply] using
    hT f profile (fderiv ℝ profile) dirichlet ψ hψ hc

end
