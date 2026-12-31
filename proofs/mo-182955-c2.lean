import OMAStatements.S_mo_182955_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_182955_c2
open scoped ENNReal

private def separated (k : ℕ) (r : ℝ) : Set (Fin k → Plane) :=
  {x | ∀ i j, i < j → 2*r ≤ dist (x i) (x j)}

private theorem meas_sep (k : ℕ) (r : ℝ) : MeasurableSet (separated k r) := by
  simp only [separated, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const
      ((measurable_pi_apply i).dist (measurable_pi_apply j))

private theorem bound (μ : Measure Plane) [IsProbabilityMeasure μ] (r : ℝ)
    (b : ℝ≥0∞) (hb : ∀ x, μ (Metric.ball x (2*r)) ≤ b) (k : ℕ) :
    (∏ j ∈ Finset.range k, (1 - (j : ℝ≥0∞) * b)) ≤
    (Measure.pi fun _ : Fin k => μ) (separated k r) := by
  classical
  induction k with
  | zero => simp [separated]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Plane) 0
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0).symm
    have hm := meas_sep (k+1) r
    rw [Finset.prod_range_succ, ← hp.measure_preimage hm.nullMeasurableSet,
      Measure.prod_apply_symm (hp.measurable hm)]
    let ν := Measure.pi fun _ : Fin k => μ
    let c := 1 - (k : ℝ≥0∞) * b
    refine le_trans (mul_le_mul_left ih c) ?_
    change ν (separated k r) * c ≤ ∫⁻ v, μ ((fun x => (x,v)) ⁻¹' (e.symm ⁻¹' separated (k+1) r)) ∂ν
    rw [mul_comm, ← setLIntegral_const,
      ← lintegral_indicator (meas_sep k r)]
    apply lintegral_mono
    intro v
    by_cases hv : v ∈ separated k r
    · rw [Set.indicator_of_mem hv]
      let U := ⋃ i, Metric.ball (v i) (2*r)
      have hu : MeasurableSet U := MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet
      have hu' : μ U ≤ (k : ℝ≥0∞) * b := by
        refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype]
        simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb (v i)))
      apply le_trans (b := μ Uᶜ)
      · rw [measure_compl hu (measure_ne_top _ _), measure_univ]
        exact tsub_le_tsub_left hu' _
      apply measure_mono
      intro x hx
      change e.symm (x,v) ∈ separated (k+1) r
      have he : e.symm (x,v) = Fin.cons (α := fun _ => Plane) x v := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      rw [he]
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases (by simp) (fun j _ => ?_) j
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact le_of_not_gt fun h => hx (Set.mem_iUnion.mpr ⟨j, Metric.mem_ball.mpr h⟩)
      · intro j
        refine Fin.cases (by simp) (fun j hij => ?_) j
        exact hv i j (Fin.succ_lt_succ_iff.mp hij)
    · rw [Set.indicator_of_notMem hv]
      exact bot_le

theorem OMA.solution : type_of% @OMA.S_mo_182955_c2.main := by
  intro S hS hpos hfin k r _
  let μ := ProbabilityTheory.cond volume S
  let : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite hpos hfin
  apply bound μ r _ _ k
  intro x
  dsimp [μ]
  rw [cond_apply hS, div_eq_mul_inv, mul_comm _ (volume S)⁻¹,
    ← EuclideanSpace.volume_ball_fin_two x (2*r)]
  exact mul_le_mul_right (measure_mono Set.inter_subset_right) _
