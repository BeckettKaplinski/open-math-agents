import OMAStatements.S_mo_379540_c2
open MeasureTheory Filter OMA.S_mo_379540_c2
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

namespace FourierTests

private theorem boundedLp {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℕ → Lp ℂ p μ}
    (h : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B) :
    ∃ B : NNReal, ∀ n, eLpNorm (f n) p μ ≤ B := by
  obtain ⟨B, hB⟩ := h
  refine ⟨B.toNNReal, fun n => ?_⟩
  rw [← Lp.enorm_def, ← ofReal_norm, ENNReal.coe_nnreal_eq]
  exact ENNReal.ofReal_le_ofReal ((hB n).trans (Real.le_coe_toNNReal B))

private theorem pairing (g f : Lp ℂ 2 μ) :
    (∑' k : ℤ, conj (fourierCoeff g k) * fourierCoeff f k) = ⟪g, f⟫_ℂ := by
  simp_rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_conj_symm]
  exact fourierBasis.tsum_inner_mul_inner g f

private theorem localPair (g f : Lp ℂ 2 μ) {s : Set Torus} (hs : MeasurableSet s)
    (hg : ∀ᵐ x ∂μ, x ∉ s → g x = 0) :
    ⟪g, f⟫_ℂ = ⟪g, ((Lp.memLp f).indicator hs).toLp _⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg, ((Lp.memLp f).indicator hs).coeFn_toLp] with x hx he
  rw [he]
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h]
  · simp [hx h]

private theorem two (f : ℕ → Lp ℂ 2 μ) (hb : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B) :
    UniformIntegrable (fun n => ⇑(f n)) 2 μ ↔ TestTwo (fun n => fourierCoeff (f n)) := by
  constructor
  · intro hu ε hε
    obtain ⟨δ, hd, h⟩ := hu.2.1 hε
    refine ⟨δ, hd, fun n s hs hm g hg => ?_⟩
    rw [pairing, localPair g (f n) hs hg]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hε.le (h n s hs hm)
  · intro ht
    refine ⟨fun n => (Lp.memLp (f n)).1, ?_, boundedLp hb⟩
    intro ε hε
    obtain ⟨δ, hd, h⟩ := ht ε hε
    refine ⟨δ, hd, fun n s hs hm => ?_⟩
    let u := (Lp.memLp (f n)).indicator hs
    let g := u.toLp _
    have hg : ∀ᵐ x ∂μ, x ∉ s → g x = 0 := by
      filter_upwards [u.coeFn_toLp] with x hx
      exact fun hn => hx.trans (Set.indicator_of_notMem hn _)
    have he := h n s hs hm g hg
    rw [pairing, localPair g (f n) hs hg] at he
    change ‖⟪g, g⟫_ℂ‖ ≤ ‖g‖ * ε at he
    rw [← inner_self_re_eq_norm, inner_self_eq_norm_sq] at he
    have hn : ‖g‖ ≤ ε := by nlinarith
    rw [show g = u.toLp _ from rfl, Lp.norm_toLp] at hn
    exact (ENNReal.le_ofReal_iff_toReal_le u.2.ne hε.le).mpr hn

private theorem evalPoly (f : Torus → ℂ) (hf : Integrable f μ) (a : ℤ →₀ ℂ) :
    (∑ k ∈ a.support, a k * fourierCoeff f (-k)) = ∫ x, poly a x * f x ∂μ := by
  simp only [poly, Finsupp.linearCombination_apply, Finsupp.sum, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc, fourierCoeff, neg_neg]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro i _
    exact (hf.fourier_smul i).const_mul (a i)

private theorem approx (g : Torus → ℂ) (hg : AEStronglyMeasurable g μ)
    (hb : ∀ x, ‖g x‖ ≤ 1) :
    ∃ a : ℕ → ℤ →₀ ℂ, (∀ n x, ‖poly (a n) x‖ ≤ 2) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => poly (a n) x) atTop (𝓝 (g x)) := by
  have hm : MemLp g 1 μ := MemLp.of_bound hg 1 (ae_of_all _ hb)
  have hd := ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 1) ENNReal.one_ne_top
  obtain ⟨v, hv, ht⟩ := mem_closure_iff_seq_limit.mp (hd (hm.toLp g))
  choose u hu using hv
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hseq : ∀ᵐ x ∂μ, Tendsto (fun n => u (φ n) x) atTop (𝓝 (g x)) := by
    have he : ∀ᵐ x ∂μ, ∀ n, v n x = u n x := by
      rw [ae_all_iff]
      intro n
      rw [← hu n]
      exact ContinuousMap.coeFn_toLp μ _
    filter_upwards [he, hφ, hm.coeFn_toLp] with x hx h1 h2
    simpa only [hx, h2] using h1
  let clip : ℂ → ℂ := fun z => z / (max 1 ‖z‖ : ℝ)
  have hc : Continuous clip := by
    unfold clip
    exact continuous_id.div (by fun_prop) (fun x => Complex.ofReal_ne_zero.mpr (by positivity))
  let w : ℕ → C(Torus, ℂ) := fun n => ⟨_, hc.comp (u (φ n)).continuous⟩
  have hw : ∀ n x, ‖w n x‖ ≤ 1 := by
    intro n x
    change ‖clip (u (φ n) x)‖ ≤ 1
    simp only [clip, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos
      (show 0 < max 1 ‖u (φ n) x‖ by positivity)]
    exact (div_le_one (by positivity)).mpr (le_max_right _ _)
  obtain ⟨r, -, hr, hr0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ha : ∀ n, ∃ a, dist (poly a) (w n) < min 1 (r n) := by
    intro n
    have hcl : w n ∈ closure (Set.range poly) := by
      change w n ∈ (LinearMap.range (Finsupp.linearCombination ℂ
        (@fourier 1))).topologicalClosure
      rw [Finsupp.range_linearCombination, span_fourier_closure_eq_top]
      trivial
    obtain ⟨_, ⟨a, rfl⟩, h⟩ := Metric.mem_closure_iff.mp hcl _ (lt_min one_pos (hr n))
    exact ⟨a, by rwa [dist_comm]⟩
  choose a ha' using ha
  have hdist (n : ℕ) (x : Torus) : dist (poly (a n) x) (w n x) < min 1 (r n) := by
    rw [dist_eq_norm]
    exact ((poly (a n) - w n).norm_coe_le_norm x).trans_lt (by rw [← dist_eq_norm]; exact ha' n)
  refine ⟨a, fun n x => ?_, ?_⟩
  · have hd := dist_triangle (poly (a n) x) (w n x) 0
    rw [dist_zero_right, dist_zero_right] at hd
    linarith [(lt_min_iff.mp (hdist n x)).1, hw n x]
  filter_upwards [hseq] with x hx
  have ht' : Tendsto (fun n => w n x) atTop (𝓝 (g x)) := by
    have hfix : clip (g x) = g x := by simp [clip, max_eq_left (hb x)]
    exact hfix ▸ (hc.tendsto _).comp hx
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz := tendsto_iff_dist_tendsto_zero.mp ht'
  exact squeeze_zero (fun n => dist_nonneg) (fun n => (dist_triangle _ (w n x) _).trans
    (add_le_add (lt_min_iff.mp (hdist n x)).2.le le_rfl)) (by simpa using hr0.add hz)

private theorem extendTest (f : Torus → ℂ) (hf : Integrable f μ) (ε C : ℝ)
    (ht : ∀ a : ℤ →₀ ℂ, (∀ x, ‖poly a x‖ ≤ 2) →
      ‖∑ k ∈ a.support, a k * fourierCoeff f (-k)‖ ≤ ε + C * ∫ x, ‖poly a x‖ ∂μ)
    (g : Torus → ℂ) (hg : AEStronglyMeasurable g μ) (hb : ∀ x, ‖g x‖ ≤ 1) :
    ‖∫ x, g x * f x ∂μ‖ ≤ ε + C * ∫ x, ‖g x‖ ∂μ := by
  obtain ⟨a, ha, hl⟩ := approx g hg hb
  have h1 : Tendsto (fun n => ∫ x, poly (a n) x * f x ∂μ) atTop
      (𝓝 (∫ x, g x * f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => 2 * ‖f x‖)
      (fun n => (poly (a n)).continuous.aestronglyMeasurable.mul hf.1) (hf.norm.const_mul 2)
    · intro n
      filter_upwards with x
      rw [Pi.mul_apply, norm_mul]
      exact mul_le_mul_of_nonneg_right (ha n x) (norm_nonneg _)
    filter_upwards [hl] with x hx
    exact hx.mul tendsto_const_nhds
  have h2 : Tendsto (fun n => ∫ x, ‖poly (a n) x‖ ∂μ) atTop (𝓝 (∫ x, ‖g x‖ ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun n => (poly (a n)).continuous.norm.aestronglyMeasurable) (integrable_const _)
    · intro n
      filter_upwards with x
      simpa using ha n x
    filter_upwards [hl] with x hx
    exact hx.norm
  refine le_of_tendsto_of_tendsto' h1.norm (tendsto_const_nhds.add
    (tendsto_const_nhds.mul h2)) fun n => ?_
  rw [← evalPoly f hf]
  exact ht _ (ha n)

private theorem one (f : ℕ → Lp ℂ 1 μ) (hb : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B) :
    UniformIntegrable (fun n => ⇑(f n)) 1 μ ↔ TestOne (fun n => fourierCoeff (f n)) := by
  have hi (n : ℕ) : Integrable (f n) μ := memLp_one_iff_integrable.mp (Lp.memLp _)
  constructor
  · intro hu ε hε
    obtain ⟨M, hM⟩ := hu.spec one_ne_zero ENNReal.one_ne_top (half_pos hε)
    refine ⟨M + 1, by positivity, fun n a ha => ?_⟩
    let s := {x | M ≤ ‖f n x‖₊}
    have hs : MeasurableSet s := measurableSet_le measurable_const
      (Lp.stronglyMeasurable (f n)).measurable.nnnorm
    have he := hM n
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
      ((hi n).indicator hs)] at he
    have ht := (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp he
    have hp : Integrable (fun x => ‖poly a x‖) μ :=
      ((poly a).continuous.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hprod := (hi n).bdd_mul (poly a).continuous.aestronglyMeasurable (ae_of_all _ ha)
    rw [evalPoly _ (hi n)]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ x, 2 * ‖s.indicator (⇑(f n)) x‖ + (↑M + 1 : ℝ) * ‖poly a x‖ ∂μ := by
        apply integral_mono hprod.norm ((((hi n).indicator hs).norm.const_mul 2).add
          (hp.const_mul _))
        intro x
        simp only [Pi.add_apply, norm_mul]
        by_cases hx : x ∈ s
        · rw [Set.indicator_of_mem hx]
          exact (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)).trans
            (le_add_of_nonneg_right (by positivity))
        · rw [Set.indicator_of_notMem hx, norm_zero, mul_zero, zero_add, mul_comm]
          have hx' : ‖f n x‖ < (M : ℝ) := lt_of_not_ge hx
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ _ := by
        rw [integral_add (((hi n).indicator hs).norm.const_mul 2) (hp.const_mul _),
          integral_const_mul, integral_const_mul]
        exact add_le_add (by linarith) le_rfl
  · intro ht
    refine ⟨fun n => (hi n).1, ?_, boundedLp hb⟩
    intro ε hε
    obtain ⟨C, hc, h⟩ := ht (ε / 2) (half_pos hε)
    refine ⟨ε / 2 / C, by positivity, fun n s hs hm => ?_⟩
    let g : Torus → ℂ := s.indicator (fun x => (‖f n x‖ : ℂ) / f n x)
    have hg : AEStronglyMeasurable g μ := by
      have hf := (Lp.stronglyMeasurable (f n)).measurable
      exact ((hf.norm.complex_ofReal.div hf).indicator hs).aestronglyMeasurable
    have hgb (x : Torus) : ‖g x‖ ≤ 1 := by
      by_cases hx : x ∈ s
      · simp only [g, Set.indicator_of_mem hx, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_norm]
        by_cases hz : f n x = 0
        · simp [hz]
        simp [norm_ne_zero_iff.mpr hz]
      · simp [g, hx]
    have hs' : (∫ x, ‖g x‖ ∂μ) ≤ μ.real s := by
      rw [← integral_indicator_one hs]
      apply integral_mono (memLp_one_iff_integrable.mp
        (MemLp.of_bound hg 1 (ae_of_all _ hgb))).norm ((integrable_const (1 : ℝ)).indicator hs)
      intro x
      by_cases hx : x ∈ s
      · simpa [hx] using hgb x
      · simp [g, hx]
    have hp (x : Torus) : g x * f n x = (‖s.indicator (⇑(f n)) x‖ : ℂ) := by
      by_cases hx : x ∈ s
      · by_cases hz : f n x = 0
        · simp [g, hx, hz]
        simp [g, hx, hz]
      · simp [g, hx]
    have he := extendTest _ (hi n) _ _ (h n) g hg hgb
    simp_rw [hp] at he
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs] at he
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm
      ((hi n).indicator hs)]
    apply ENNReal.ofReal_le_ofReal
    have hm' := hs'.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hm)
    have hm'' := (le_div_iff₀ hc).mp hm'
    exact (le_abs_self _).trans (he.trans (by linarith))

end FourierTests

theorem OMA.solution : type_of% @OMA.S_mo_379540_c2.main :=
  ⟨FourierTests.one, FourierTests.two⟩
