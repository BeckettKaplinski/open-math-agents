import OMAStatements.S_mo_302523
-- Source: https://mathoverflow.net/questions/302523
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6f1ef6d260398f7d9c58deab14404e5ff7c55943/proofs/mo-302523.lean
-- Credit: @siddsg7 for the argument and formalization.
-- The bounds are conditional on covariance control for the chosen finite grid.

open OMA.S_mo_302523 Filter MeasureTheory Finset

-- Integrate D² times the miss indicator against the pointwise upper bound (X − D)²,
-- where X counts visits and D = C + np. The row bound makes this integral at most CD.
theorem OMA.solution : type_of% @OMA.S_mo_302523.main := by
  refine ⟨fun hit => eventually_all.2 fun b =>
    (em (∃ i, hit b i)).elim
      (fun ⟨i, h⟩ => (eventually_gt_atTop i).mono (by grind))
      fun h => .of_forall (by grind), ?_⟩
  intro B Ω _ _ μ _ A p C n h x y m e r
  refine (fun z => ⟨z, ?_⟩) ?_
  swap
  · have s := sum_le_sum fun b (_ : b ∈ univ) => (z b).2
    exact ⟨s, (measureReal_iUnion_fintype_le _).trans s⟩
  · intro b
    generalize A b = A, p b = p, C b = C, x b = x, y b = y, m b = m, e b = e, r b = r
    have I : Integrable (1 : Ω → ℝ) μ := integrable_const _
    generalize d : C + n * p = D
    have v : 0 < D := d ▸ by positivity
    have M : MeasurableSet (missed A n) := by unfold missed; measurability
    have t : (fun ω => D^2 * (missed A n).indicator 1 ω) ≤ fun ω =>
        D^2 - 2 * D * (∑ i ∈ range n, (A i).indicator 1 ω) +
          ∑ i ∈ range n, ∑ j ∈ range n, (A i ∩ A j).indicator 1 ω := by
      intro ω
      simp only [Set.inter_indicator_one, Pi.mul_apply, ← mul_sum, ← sum_mul, ← sq, ← sub_sq]
      by_cases h : ω ∈ missed A n
      · rw [sum_eq_zero fun i j => Set.indicator_of_notMem (by simp_all [missed]) _]
        simp [h]
      · simp [h, sq_nonneg]
    have k := integral_mono (μ := μ) (by fun_prop)
      (by fun_prop (disch := measurability)) t
    simp (disch := fun_prop (disch := measurability)) only
      [integral_add, integral_sub, integral_const_mul, integral_finsetSum] at k
    have u := sum_le_sum r
    simp [M, m, MeasurableSet.inter, e, sum_sub_distrib] at k u
    constructor
    · refine max_le measureReal_nonneg ?_
      rw [missed, probReal_compl_eq_one_sub (by measurability)]
      simpa [e] using sub_le_sub_left (measureReal_biUnion_finset_le (μ := μ) (range n) A) 1
    rw [le_div_iff₀ v]
    refine le_of_mul_le_mul_left ?_ v
    subst D
    linarith
