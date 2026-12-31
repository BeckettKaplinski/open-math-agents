import OMAStatements.S_mo_408565_c2

open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal

namespace SublevelVolume

variable {d n : ℕ}

open OMA.S_mo_408565_c2

private lemma sublevel_measurable {f : Fin n → (Fin d → ℝ) → ℝ}
    (hf : ∀ i, AnalyticOnNhd ℝ (f i) (cube d)) (a : ℝ) :
    MeasurableSet (sublevel f a) := by
  have hB : IsOpen (cube d) := by
    simp only [cube, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)
  have he : sublevel f a = cube d ∩ ⋂ i, (cube d ∩ f i ⁻¹' Iio a) := by
    ext x
    simp [sublevel]
    intro hx
    simp [hx]
  rw [he]
  exact (hB.inter (isOpen_iInter_of_finite fun i =>
    (hf i).continuousOn.isOpen_inter_preimage hB isOpen_Iio)).measurableSet

private lemma sublevel_compact {f : Fin n → (Fin d → ℝ) → ℝ} (a : ℝ) :
    IsCompact (closure (sublevel f a)) := by
  apply (isCompact_Icc (a := (0 : Fin d → ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_Icc
  exact fun x hx => ⟨fun j => (hx.1 j).1.le, fun j => (hx.1 j).2.le⟩

private noncomputable def spaceDeriv (Φ : ℝ × (Fin d → ℝ) → (Fin d → ℝ)) (z : ℝ × (Fin d → ℝ)) :=
  (fderiv ℝ Φ z).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ))

private lemma spaceDeriv_spec {Φ : ℝ × (Fin d → ℝ) → (Fin d → ℝ)}
    {r : ℝ} {x : Fin d → ℝ} (h : AnalyticAt ℝ Φ (r, x)) :
    HasFDerivAt (fun y => Φ (r, y)) (spaceDeriv Φ (r, x)) x :=
  h.differentiableAt.hasFDerivAt.comp x (hasFDerivAt_prodMk_right r x)

private lemma jacobian_analytic {Φ : ℝ × (Fin d → ℝ) → (Fin d → ℝ)}
    {z : ℝ × (Fin d → ℝ)} (h : AnalyticAt ℝ Φ z) :
    AnalyticAt ℝ (fun w => (spaceDeriv Φ w).det) z := by
  change AnalyticAt ℝ (fun w => LinearMap.det (spaceDeriv Φ w).toLinearMap) z
  simp_rw [← LinearMap.det_toMatrix', Matrix.det_apply', LinearMap.toMatrix'_apply]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun j _ => ?_
  let v : ℝ × (Fin d → ℝ) := (0, Pi.single j 1)
  let ev := ContinuousLinearMap.apply ℝ (Fin d → ℝ) v
  let coord : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (σ j)
  exact ((coord.comp ev).analyticAt _).comp h.fderiv

section Integration

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- 在空间变量上平移展开中心后，用同一列数控制所有新系数。 -/
private noncomputable def majorant (p : FormalMultilinearSeries ℝ E ℝ)
    (ρ : ℝ≥0) (k : ℕ) : ℝ≥0 :=
  ∑' s : Σ l : ℕ, {s : Finset (Fin (k + l)) // s.card = l}, ‖p (k + s.1)‖₊ * ρ ^ s.1

private lemma majorant_summable {p : FormalMultilinearSeries ℝ E ℝ} {ρ u : ℝ≥0}
    (h : (ρ : ℝ≥0∞) + u < p.radius) :
    Summable (fun k => majorant p ρ k * u ^ k) := by
  simpa only [majorant, ← NNReal.tsum_mul_right] using
    (NNReal.summable_sigma.1 (p.changeOriginSeries_summable_aux₁ h)).2

private lemma majorant_bound {p : FormalMultilinearSeries ℝ E ℝ} {ρ : ℝ≥0}
    (hρ : (ρ : ℝ≥0∞) < p.radius) {y : E} (hy : ‖y‖₊ ≤ ρ) (k : ℕ) :
    ‖p.changeOrigin y k‖₊ ≤ majorant p ρ k := by
  have hy' := (ENNReal.coe_le_coe.mpr hy).trans_lt hρ
  refine (p.nnnorm_changeOrigin_le k hy').trans ?_
  exact (p.changeOriginSeries_summable_aux₂ hy' k).tsum_le_tsum
    (fun s => mul_le_mul_right (pow_le_pow_left' hy _) _)
    (p.changeOriginSeries_summable_aux₂ hρ k)

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/- 在一个收敛球内逐项积分。空间平移 y x 和参数增量 t • v 分开处理。 -/
private lemma local_integral {g : ℝ × E → ℝ} {a : ℝ} {b : E}
    {p : FormalMultilinearSeries ℝ (ℝ × E) ℝ} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall g p (a, b) R) {ρ : ℝ≥0} (hρ : (ρ : ℝ≥0∞) < R)
    {μ : Measure E} {s : Set E} (hs : MeasurableSet s) (hfin : μ s ≠ ∞)
    (hsub : ∀ x ∈ s, ‖((0 : ℝ), x - b)‖₊ ≤ ρ) :
    AnalyticAt ℝ (fun r => ∫ x in s, g (r, x) ∂μ) a := by
  let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.mpr hfin
  let y : E → ℝ × E := fun x => (0, x - b)
  let v : ℝ × E := (1, 0)
  let c (k : ℕ) (x : E) := p.changeOrigin (y x) k (fun _ => v)
  have hy (x : E) (hx : x ∈ s) : (‖y x‖₊ : ℝ≥0∞) < R :=
    (ENNReal.coe_le_coe.mpr (hsub x hx)).trans_lt hρ
  have hc (k : ℕ) : ContinuousOn (c k) s := by
    intro x hx
    have hd := (p.hasFPowerSeriesOnBall_changeOrigin k (hp.r_pos.trans_le hp.r_le)).analyticAt_of_mem
      (mem_eball_zero_iff.mpr ((hy x hx).trans_le hp.r_le))
    have cy : Continuous y := by unfold y; fun_prop
    exact ((continuous_eval_const (fun _ : Fin k => v)).continuousAt.comp
      (hd.continuousAt.comp cy.continuousAt)).continuousWithinAt
  have hbound (k : ℕ) (x : E) (hx : x ∈ s) : ‖c k x‖₊ ≤ majorant p ρ k := by
    have h := (p.changeOrigin (y x) k).le_opNNNorm (fun _ => v)
    apply le_trans _ (majorant_bound (hρ.trans_le hp.r_le) (hsub x hx) k)
    simpa [c, y, v] using h
  refine ⟨FormalMultilinearSeries.ofScalars ℝ (fun k => ∫ x in s, c k x ∂μ),
    hasFPowerSeriesAt_iff.mpr ?_⟩
  filter_upwards [Metric.eball_mem_nhds (0 : ℝ) (tsub_pos_of_lt hρ)] with t ht
  have ht' : (ρ : ℝ≥0∞) + ‖t‖₊ < R := by
    rw [add_comm, ← lt_tsub_iff_right]
    exact mem_eball_zero_iff.mp ht
  simp only [FormalMultilinearSeries.coeff_ofScalars, ← integral_smul]
  let M (k : ℕ) : ℝ := (majorant p ρ k * ‖t‖₊ ^ k : ℝ≥0)
  have hM : Summable M := NNReal.summable_coe.mpr (majorant_summable (ht'.trans_le hp.r_le))
  refine hasSum_integral_of_dominated_convergence (fun k _ => M k) ?_ ?_
    (Eventually.of_forall fun _ => hM) (integrable_const _) ?_
  · intro k
    exact ((continuousOn_const (c := t ^ k)).smul (hc k)).aestronglyMeasurable hs
  · intro k
    filter_upwards [ae_restrict_mem hs] with x hx
    simpa [M, norm_smul, norm_pow, mul_comm] using
      NNReal.coe_le_coe.mpr (mul_le_mul_left (hbound k x hx) (‖t‖₊ ^ k))
  · filter_upwards [ae_restrict_mem hs] with x hx
    have ht'' : (t, (0 : E)) ∈ Metric.eball (0 : ℝ × E) (R - ‖y x‖₊) := by
      rw [mem_eball_zero_iff, lt_tsub_iff_right, add_comm]
      simpa [y, enorm_eq_nnnorm] using (add_le_add_left (ENNReal.coe_le_coe.mpr (hsub x hx))
        (‖t‖₊ : ℝ≥0∞)).trans_lt ht'
    have hsum := (hp.changeOrigin (hy x hx)).hasSum ht''
    have he (k : ℕ) : p.changeOrigin (y x) k (fun _ => (t, (0 : E))) = t ^ k • c k x := by
      simpa [c, v] using (p.changeOrigin (y x) k).map_smul_univ
        (fun _ => t) (fun _ => v)
    simp only [he] at hsum
    simpa [y, Prod.mk_add_mk, add_sub_cancel] using hsum

/- 紧性给出有限覆盖。允许在每个邻域中取任意可测子集，从而可以把重叠部分
只计入一次，无须解析的单位分解。 -/
private lemma integral_analytic {g : ℝ × E → ℝ} {a : ℝ}
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {K s : Set E}
    (hK : IsCompact K) (hs : MeasurableSet s) (hsK : s ⊆ K)
    (hg : ∀ x ∈ K, AnalyticAt ℝ g (a, x)) :
    AnalyticAt ℝ (fun r => ∫ x in s, g (r, x) ∂μ) a := by
  have hnear : ∀ᶠ r in 𝓝 a, ∀ x ∈ K, AnalyticAt ℝ g (r, x) :=
    hK.eventually_forall_of_forall_eventually (fun x hx => (hg x hx).eventually_analyticAt)
  let P (u : Set E) := ∃ w : Set E, MeasurableSet w ∧ u ⊆ w ∧
    ∀ t : Set E, MeasurableSet t → t ⊆ w → t ⊆ K →
      AnalyticAt ℝ (fun r => ∫ x in t, g (r, x) ∂μ) a
  have key : P K := by
    refine hK.induction_on (p := P) ?_ ?_ ?_ ?_
    · refine ⟨∅, MeasurableSet.empty, Subset.rfl, ?_⟩
      intro t _ ht _
      rw [subset_empty_iff.mp ht]
      simp only [setIntegral_empty]
      exact analyticAt_const
    · rintro u v huv ⟨w, hw, hvw, h⟩
      exact ⟨w, hw, huv.trans hvw, h⟩
    · rintro u v ⟨U, hU, hu, h₁⟩ ⟨V, hV, hv, h₂⟩
      refine ⟨U ∪ V, hU.union hV, union_subset_union hu hv, ?_⟩
      intro t ht htv htk
      have hdiff : t \ (t ∩ U) ⊆ V := by
        rintro x ⟨hx, hx'⟩
        exact (htv hx).resolve_left (fun h => hx' ⟨hx, h⟩)
      have hleft := h₁ _ (ht.inter hU) inter_subset_right (inter_subset_left.trans htk)
      have hright := h₂ _ (ht.diff (ht.inter hU)) hdiff (sdiff_subset.trans htk)
      apply (hright.add hleft).congr
      filter_upwards [hnear] with r hr
      have hc : ContinuousOn (fun x => g (r, x)) K :=
        fun x hx => (hr x hx).curry_right.continuousAt.continuousWithinAt
      have hi : IntegrableOn (fun x => g (r, x)) t μ :=
        (hc.integrableOn_compact hK).mono_set htk
      exact eq_sub_iff_add_eq.mp (setIntegral_sdiff (ht.inter hU) hi inter_subset_left)
    · intro b hb
      obtain ⟨p, R, hp⟩ := hg b hb
      obtain ⟨ρ, hpos, hρ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
      let U := {x : E | ‖((0 : ℝ), x - b)‖₊ < ρ}
      have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
      have hbU : b ∈ U := by simpa [U] using ENNReal.coe_pos.mp hpos
      refine ⟨U, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hbU),
        U, ho.measurableSet, Subset.rfl, ?_⟩
      intro t ht htU htk
      exact local_integral hp hρ ht (measure_ne_top_of_subset htk hK.measure_ne_top)
        (fun x hx => (show ‖((0 : ℝ), x - b)‖₊ < ρ from htU hx).le)
  obtain ⟨w, _, hw, h⟩ := key
  exact h s hs (hsK.trans hw) hsK

end Integration

end SublevelVolume

open SublevelVolume OMA.S_mo_408565_c2

theorem OMA.solution : type_of% @OMA.S_mo_408565_c2.main := by
  intro d n f hf a Φ hbase hΦ hbij
  have hs := sublevel_measurable hf a
  have hK := sublevel_compact (f := f) a
  let J := fun z => (spaceDeriv Φ z).det
  have hJ : ∀ x ∈ closure (sublevel f a), AnalyticAt ℝ J (a, x) :=
    fun x hx => jacobian_analytic (hΦ x hx)
  have hpos : ∀ᶠ r in 𝓝 a, ∀ x ∈ closure (sublevel f a), 0 < J (r, x) := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    have hid : HasFDerivAt (fun y => Φ (a, y)) (ContinuousLinearMap.id ℝ _) x := by
      simp only [hbase]
      exact hasFDerivAt_id x
    have hone : J (a, x) = 1 := by
      unfold J
      rw [(spaceDeriv_spec (hΦ x hx)).unique hid]
      exact LinearMap.det_id
    exact (hJ x hx).continuousAt.eventually (lt_mem_nhds (by rw [hone]; exact zero_lt_one))
  have hreg : ∀ᶠ r in 𝓝 a, ∀ x ∈ closure (sublevel f a), AnalyticAt ℝ Φ (r, x) :=
    hK.eventually_forall_of_forall_eventually (fun x hx => (hΦ x hx).eventually_analyticAt)
  apply (integral_analytic (μ := volume) hK hs subset_closure hJ).congr
  filter_upwards [hbij, hpos, hreg] with r hr hp hd
  have hc := integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x hx => (spaceDeriv_spec (hd x (subset_closure hx))).hasFDerivWithinAt)
    hr.injOn (fun _ => (1 : ℝ))
  rw [hr.image_eq, setIntegral_const] at hc
  simp only [smul_eq_mul, mul_one] at hc
  unfold V
  refine Eq.trans ?_ hc.symm
  apply setIntegral_congr_fun hs
  intro x hx
  exact (abs_of_pos (hp x (subset_closure hx))).symm
