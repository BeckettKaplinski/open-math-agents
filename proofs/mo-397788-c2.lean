import OMAStatements.S_mo_397788_c2

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_397788_c2.main := by
  intro Ω m0 μ hμ ℱ X p hp _hpfin hs hX
  letI : Fact (1 ≤ p) := ⟨hp.le⟩
  let u : ℕ → Lp ℝ p μ := fun n => (hX n).toLp (X n)
  constructor
  · rintro ⟨Y, hY, hlim⟩
    have ht : Tendsto u atTop (𝓝 (hY.toLp Y)) :=
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hX Y hY).mpr hlim
    exact ht.isCompact_insert_range.totallyBounded.subset (Set.subset_insert _ _)
  intro htb
  have hc : IsCompact (closure (Set.range u)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
  have hu : ∀ n, u n ∈ closure (Set.range u) :=
    fun n => subset_closure (Set.mem_range_self n)
  obtain ⟨R, hR⟩ := hc.bddAbove_image continuous_nnnorm.continuousOn
  have hb : ∀ n, eLpNorm (X n) p μ ≤ (R : ℝ≥0∞) := by
    intro n
    rw [← Lp.enorm_toLp (hX n)]
    exact ENNReal.coe_le_coe.mpr (hR ⟨u n, hu n, rfl⟩)
  have h1 : ∀ n, eLpNorm (X n) 1 μ ≤ (R : ℝ≥0∞) := fun n =>
    (eLpNorm_le_eLpNorm_of_exponent_le hp.le (hX n).1).trans (hb n)
  let Y := ℱ.limitProcess X μ
  have hY : MemLp Y p μ := hs.memLp_limitProcess hb
  have hm : TendstoInMeasure μ X atTop Y :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hX n).1) (hs.ae_tendsto_limitProcess h1)
  refine ⟨Y, hY, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' X hX Y hY).mp ?_⟩
  change Tendsto u atTop (𝓝 (hY.toLp Y))
  apply hc.tendsto_nhds_of_unique_mapClusterPt (Eventually.of_forall hu)
  intro z _ hz
  obtain ⟨φ, hφ, ht⟩ := hz.tendsto_subseq
  have hz' : TendstoInMeasure μ (X ∘ φ) atTop z :=
    (tendstoInMeasure_of_tendsto_Lp ht).congr_left (fun n => (hX (φ n)).coeFn_toLp)
  exact Lp.ext ((tendstoInMeasure_ae_unique hz' (hm.comp hφ.tendsto_atTop)).trans
    hY.coeFn_toLp.symm)
