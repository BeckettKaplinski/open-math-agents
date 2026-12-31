import OMAStatements.S_mo_270722_c2

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open OMA.S_mo_270722_c2

/-!
在稀疏的一列样本量上安排大跳跃。每个两点分布已中心化、方差为一，
混合后仍然如此，且所有样本几乎处处不小于 -1。
用正部平方作测试函数，可将样本尾部的下界传给标准化和，
再用高斯四阶矩得到对所有耦合都成立的误差下界。
-/
namespace SlowCLT

noncomputable def excess (t x : ℝ) : ℝ := (max (x - t) 0) ^ 2

lemma excess_meas (t : ℝ) : Measurable (excess t) := by
  unfold excess
  fun_prop

lemma excess_int {ν : Measure ℝ} (h : Integrable (fun x : ℝ => x ^ 2) ν)
    {t : ℝ} (ht : 0 ≤ t) : Integrable (excess t) ν := by
  refine h.mono' (excess_meas t).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, excess, abs_of_nonneg (sq_nonneg _)]
  rcases le_total x t with hx | hx
  · rw [max_eq_right (sub_nonpos.mpr hx), zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  · rw [max_eq_left (sub_nonneg.mpr hx)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hx) (sub_le_self _ ht) _

noncomputable def weight (k : ℕ) : ℝ := 1 / 2 / 2 ^ k

lemma weight_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity

lemma weights : HasSum weight 1 := hasSum_geometric_two' 1

/-- 在 a 和 -1/a 上分配总质量 w。 -/
noncomputable def block (w a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (w / (1 + a^2)) • Measure.dirac a +
  ENNReal.ofReal (w * a^2 / (1 + a^2)) • Measure.dirac (-1 / a)

lemma block_mass {w : ℝ} (hw : 0 ≤ w) (a : ℝ) :
    block w a Set.univ = ENNReal.ofReal w := by
  simp only [block, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp

lemma block_int (w a : ℝ) (f : ℝ → ℝ) : Integrable f (block w a) := by
  unfold block
  apply Integrable.add_measure <;>
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma block_eval {w : ℝ} (hw : 0 ≤ w) (a : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂block w a) =
      w / (1 + a^2) * f a + w * a^2 / (1 + a^2) * f (-1 / a) := by
  obtain ⟨h₁, h₂⟩ := integrable_add_measure.mp (block_int w a f)
  unfold block
  rw [integral_add_measure h₁ h₂, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul]

lemma block_second {w a : ℝ} (hw : 0 ≤ w) (ha : 0 < a) :
    (∫ x : ℝ, x ^ 2 ∂block w a) = w := by
  rw [block_eval hw]
  field_simp
  ring

lemma block_mean {w a : ℝ} (hw : 0 ≤ w) (ha : 0 < a) :
    (∫ x : ℝ, x ∂block w a) = 0 := by
  rw [block_eval hw]
  field_simp
  ring

lemma block_support (w : ℝ) {a : ℝ} (ha : 1 ≤ a) :
    ∀ᵐ x ∂block w a, -1 ≤ x := by
  apply ae_add_measure_iff.mpr
  constructor <;> refine Measure.ae_smul_measure ?_ _ <;>
    rw [ae_dirac_iff (p := fun x : ℝ => -1 ≤ x) measurableSet_Ici]
  · linarith
  · rw [le_div_iff₀ (by linarith : 0 < a)]
    linarith

lemma block_excess {w a t : ℝ} (hw : 0 ≤ w) (ha : 1 ≤ a) (ht : 2 * t ≤ a) :
    w / 8 ≤ ∫ x, excess t x ∂block w a := by
  rw [block_eval hw]
  have h₁ : 1 ≤ a^2 := one_le_pow₀ ha
  have h₂ : a^2 / 4 ≤ excess t a := by
    have h : a / 2 ≤ max (a - t) 0 := le_max_of_le_left (by linarith)
    unfold excess
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ a / 2) h 2]
  refine le_add_of_le_of_nonneg ?_ (by unfold excess; positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h₂ hw, mul_le_mul_of_nonneg_left h₁ hw]

/-- 各分量可以独立选取跳跃高度。 -/
lemma make_law (a : ℕ → ℝ) (ha : ∀ k, 1 ≤ a k) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Integrable id ν ∧
      (∫ x : ℝ, x ∂ν) = 0 ∧ Integrable (fun x : ℝ => x ^ 2) ν ∧
      (∫ x : ℝ, x ^ 2 ∂ν) = 1 ∧ (∀ᵐ x ∂ν, -1 ≤ x) ∧
      ∀ k : ℕ, ∀ t : ℝ, 0 ≤ t → 2 * t ≤ a k → weight k / 8 ≤ ∫ x, excess t x ∂ν := by
  let μ := fun k => block (weight k) (a k)
  let ν := Measure.sum μ
  have hp (k : ℕ) := (weight_pos k).le
  have ha' (k : ℕ) : 0 < a k := lt_of_lt_of_le zero_lt_one (ha k)
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [show ∀ k, μ k Set.univ = ENNReal.ofReal (weight k) from
      fun k => block_mass (hp k) (a k)]
    rw [← ENNReal.ofReal_tsum_of_nonneg hp weights.summable, weights.tsum_eq, ENNReal.ofReal_one]
  have hsecond (k : ℕ) : (∫ x : ℝ, x ^ 2 ∂μ k) = weight k :=
    block_second (hp k) (ha' k)
  have h₂ : Integrable (fun x : ℝ => x ^ 2) ν := by
    apply integrable_sum_measure (fun k => block_int (weight k) (a k) _)
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))]
    exact weights.summable.congr (fun k => (hsecond k).symm)
  have h₁ : Integrable id ν :=
    ((memLp_two_iff_integrable_sq (f := id) (by fun_prop)).mpr h₂).integrable (by norm_num)
  refine ⟨ν, hprob, h₁, ?_, h₂, ?_, ?_, ?_⟩
  · change (∫ x, id x ∂Measure.sum μ) = 0
    rw [integral_sum_measure h₁]
    have hm (k : ℕ) : (∫ x, id x ∂μ k) = 0 := block_mean (hp k) (ha' k)
    simp_rw [hm, tsum_zero]
  · rw [integral_sum_measure h₂]
    simp_rw [hsecond, weights.tsum_eq]
  · exact Measure.ae_sum_iff.mpr (fun k => block_support _ (ha k))
  · intro k t ht hat
    exact (block_excess (hp k) (ha k) hat).trans
      (integral_mono_measure (Measure.le_sum μ k)
        (ae_of_all _ fun _ => sq_nonneg _) (excess_int h₂ ht))

/-- 若至少有一个样本超过 2n，其余样本最多抵消 n - 1。
保留每个样本超过 2n 的部分并求和，即可同时计入所有大跳跃。 -/
lemma sum_excess {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, -1 ≤ x i) :
    (∑ i, excess (2 * n) (x i)) / (n : ℝ) ≤
      excess (Real.sqrt n) ((∑ i, x i) / Real.sqrt n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos_of_pos hn'
  let y := fun i => max (x i - 2 * (n : ℝ)) 0
  have hy (i) : 0 ≤ y i := le_max_right _ _
  have hsum : ∑ i, y i ≤ max ((∑ i, x i) - (n : ℝ)) 0 := by
    by_cases h : ∃ i, 2 * (n : ℝ) ≤ x i
    · obtain ⟨i, hi⟩ := h
      have hpos (j) (_ : j ∈ Finset.univ) : 0 ≤ x j + 1 - y j := by
        exact sub_nonneg.mpr (max_le (by linarith) (by linarith [hx j]))
      have hdiff := Finset.single_le_sum hpos (Finset.mem_univ i)
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hdiff
      have hyi : y i = x i - 2 * (n : ℝ) := max_eq_left (sub_nonneg.mpr hi)
      rw [hyi] at hdiff
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at hdiff
      exact le_max_of_le_left (by linarith)
    · push Not at h
      have hz (i) : y i = 0 := max_eq_right (sub_nonpos.mpr (h i).le)
      simp only [hz, Finset.sum_const_zero]
      exact le_max_right _ _
  have heq : max ((∑ i, x i) - (n : ℝ)) 0 =
      max ((∑ i, x i) / Real.sqrt n - Real.sqrt n) 0 * Real.sqrt n := by
    rw [max_mul_of_nonneg _ _ hs.le, sub_mul, div_mul_cancel₀ _ hs.ne',
      Real.mul_self_sqrt hn'.le, zero_mul]
  rw [heq] at hsum
  rw [div_le_iff₀ hn']
  calc
    _ ≤ (∑ i, y i) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => hy i)
    _ ≤ (max ((∑ i, x i) / Real.sqrt n - Real.sqrt n) 0 * Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg (fun i _ => hy i)) hsum 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt hn'.le]; rfl

lemma integral_comp_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {ν : Measure ℝ} {f : Ω → ℝ} (hf : MeasurePreserving f μ ν)
    {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable]

lemma law_lower {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    (h₂ : Integrable (fun x : ℝ => x ^ 2) ν) (hx : ∀ᵐ x ∂ν, -1 ≤ x)
    (hi : Integrable (excess (Real.sqrt n)) (sumLaw ν n)) :
    (∫ x, excess (2 * n) x ∂ν) ≤ ∫ s, excess (Real.sqrt n) s ∂sumLaw ν n := by
  let μ := Measure.pi (fun _ : Fin n => ν)
  let S := fun x : Fin n → ℝ => (∑ i, x i) / Real.sqrt n
  have hS : MeasurePreserving S μ (sumLaw ν n) := ⟨by unfold S; fun_prop, rfl⟩
  have he (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ => x i) μ ν :=
    measurePreserving_eval (fun _ : Fin n => ν) i
  have hx' : ∀ᵐ x ∂μ, ∀ i, -1 ≤ x i :=
    ae_all_iff.mpr (fun i => (he i).quasiMeasurePreserving.ae hx)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hfi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x : Fin n → ℝ => excess (2 * n) (x i)) μ :=
    (he i).integrable_comp_of_integrable (excess_int h₂ (by positivity))
  calc
    _ = ∫ x, (∑ i, excess (2 * n) (x i)) / (n : ℝ) ∂μ := by
      rw [integral_div, integral_finsetSum _ hfi]
      simp_rw [fun i => integral_comp_eq (he i) (excess_meas (2 * n))]
      simp [mul_div_cancel_left₀ _ hn'.ne']
    _ ≤ ∫ x, excess (Real.sqrt n) (S x) ∂μ := by
      refine integral_mono_ae ((integrable_finsetSum _ hfi).div_const _)
        (hS.integrable_comp_of_integrable hi) ?_
      filter_upwards [hx'] with x h
      exact sum_excess hn x h
    _ = _ := integral_comp_eq hS (excess_meas _)

/-- 用任意耦合中的误差和高斯四阶矩控制标准化和的尾部。 -/
lemma point_upper {n : ℕ} (hn : 0 < n) (s g : ℝ) :
    excess (Real.sqrt n) s ≤ 2 * (g - s)^2 + 2 * (g^4 / (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs := Real.sqrt_pos_of_pos hn'
  have hg : g - Real.sqrt n ≤ g^2 / Real.sqrt n := by
    rw [le_div_iff₀ hs]
    nlinarith [sq_nonneg (g - Real.sqrt n), sq_nonneg g]
  have hb : max (s - Real.sqrt n) 0 ≤ |g - s| + g^2 / Real.sqrt n :=
    max_le (by linarith [neg_le_abs (g - s)]) (by positivity)
  calc
    _ ≤ (|g - s| + g^2 / Real.sqrt n)^2 :=
      pow_le_pow_left₀ (le_max_right _ _) hb _
    _ ≤ 2 * |g - s|^2 + 2 * (g^2 / Real.sqrt n)^2 := by
      nlinarith only [sq_nonneg (|g - s| - g^2 / Real.sqrt n)]
    _ = _ := by rw [sq_abs, div_pow, Real.sq_sqrt hn'.le, ← pow_mul]

noncomputable def fourth : ℝ := ∫ x : ℝ, x^4 ∂gaussianReal 0 1

lemma fourth_int : Integrable (fun x : ℝ => x^4) (gaussianReal 0 1) := by
  have h : MemLp id (↑(4 : ℕ) : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by simp)
  simpa only [id_eq, Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
    h.integrable_norm_pow (p := 4) (by decide)

lemma coupling_bound {ν : Measure ℝ} [IsProbabilityMeasure ν] {n : ℕ} (hn : 0 < n)
    (h₂ : Integrable (fun x : ℝ => x ^ 2) ν) (hx : ∀ᵐ x ∂ν, -1 ≤ x)
    {π : Measure (ℝ × ℝ)} (hf : π.map Prod.fst = sumLaw ν n)
    (hg : π.map Prod.snd = gaussianReal 0 1)
    (hc : Integrable (fun z : ℝ × ℝ => (z.2 - z.1) ^ 2) π) :
    (∫ x, excess (2 * n) x ∂ν) ≤
      2 * (∫ z, (z.2 - z.1)^2 ∂π) + 2 * (fourth / (n : ℝ)) := by
  have hF : MeasurePreserving Prod.fst π (sumLaw ν n) := ⟨measurable_fst, hf⟩
  have hG : MeasurePreserving Prod.snd π (gaussianReal 0 1) := ⟨measurable_snd, hg⟩
  have h4 : Integrable (fun z => z.2 ^ 4) π := hG.integrable_comp_of_integrable fourth_int
  have hright : Integrable (fun z => 2 * (z.2 - z.1)^2 + 2 * (z.2^4 / (n : ℝ))) π :=
    (hc.const_mul 2).add ((h4.div_const (n : ℝ)).const_mul 2)
  have ht : Integrable (fun z => excess (Real.sqrt n) z.1) π := by
    refine hright.mono' ((excess_meas _).comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ excess _ _ from sq_nonneg _)]
    exact point_upper hn _ _
  have hts : Integrable (excess (Real.sqrt n)) (sumLaw ν n) :=
    (hF.integrable_comp (excess_meas _).aestronglyMeasurable).mp ht
  calc
    _ ≤ ∫ s, excess (Real.sqrt n) s ∂sumLaw ν n := law_lower hn h₂ hx hts
    _ = ∫ z, excess (Real.sqrt n) z.1 ∂π := (integral_comp_eq hF (excess_meas _)).symm
    _ ≤ ∫ z, 2 * (z.2 - z.1)^2 + 2 * (z.2^4 / (n : ℝ)) ∂π :=
      integral_mono ht hright (fun z => point_upper hn z.1 z.2)
    _ = _ := by
      have he : (∫ z, z.2^4 ∂π) = fourth :=
        integral_comp_eq hG (g := fun x => x^4) (by fun_prop)
      rw [integral_add (hc.const_mul 2) ((h4.div_const (n : ℝ)).const_mul 2),
        integral_const_mul, integral_const_mul, integral_div, he]

/-- 第 k 步选取足够大的样本量，使常数不超过 k 且指数不小于 1/(k+1)
的所有候选误差界均与第 k 个分量的尾部下界矛盾。 -/
lemma pick_size (k : ℕ) : ∃ n : ℕ, 0 < n ∧ k ≤ n ∧
    2 * ((k : ℝ) * (n : ℝ) ^ (-(1 / ((k : ℝ) + 1)))) +
      2 * (fourth / (n : ℝ)) < weight k / 8 := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / ((k : ℝ) + 1)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < 1 / ((k : ℝ) + 1))).comp
      tendsto_natCast_atTop_atTop
  have hf : Tendsto (fun n : ℕ => fourth / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim := ((hr.const_mul (k : ℝ)).const_mul 2).add (hf.const_mul 2)
  simp only [mul_zero, add_zero] at hlim
  have hsmall := hlim.eventually (gt_mem_nhds (div_pos (weight_pos k) (by norm_num : (0 : ℝ) < 8)))
  exact ((eventually_gt_atTop 0).and ((eventually_ge_atTop k).and hsmall)).exists

end SlowCLT

open SlowCLT

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_270722_c2.main) := by
  intro claim
  choose n hn using pick_size
  let a : ℕ → ℝ := fun k => 4 * (n k : ℝ)
  have ha (k : ℕ) : 1 ≤ a k := by
    have h : (1 : ℝ) ≤ n k := by exact_mod_cast (hn k).1
    unfold a
    linarith
  obtain ⟨ν, hprob, h₁, hm, h₂, hv, hx, htail⟩ := make_law a ha
  obtain ⟨α, C, hα, _, N, hcouple⟩ := claim ν h₁ hm h₂ hv
  have hα' : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) < α :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hα)
  have hC' : ∀ᶠ k : ℕ in atTop, C ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)
  obtain ⟨k, hNk, hCk, hαk⟩ := ((eventually_ge_atTop N).and (hC'.and hα')).exists
  obtain ⟨hpos, hkn, hsmall⟩ := hn k
  obtain ⟨π, _, hf, hg, hc, hrate⟩ := hcouple (n k) hpos
  have hlo := htail k (2 * (n k : ℝ)) (by positivity) (by unfold a; linarith)
  have hbound := hlo.trans (coupling_bound hpos h₂ hx hf hg hc)
  have hn' : (1 : ℝ) ≤ n k := by exact_mod_cast hpos
  have hcost : (∫ z, (z.2 - z.1)^2 ∂π) ≤
      (k : ℝ) * (n k : ℝ) ^ (-(1 / ((k : ℝ) + 1))) := by
    refine (hrate (hNk.trans hkn)).trans ?_
    exact mul_le_mul hCk (Real.rpow_le_rpow_of_exponent_le hn' (neg_le_neg hαk.le))
      (by positivity) (by positivity)
  exact (not_le_of_gt hsmall) (hbound.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hcost (by norm_num : (0 : ℝ) ≤ 2)) _))
