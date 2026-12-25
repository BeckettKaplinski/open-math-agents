import OMAStatements.S_mo_473306
-- Same argument (toggle one bit of a generic point; Baire category on the Cantor cube), now inlined into one proof;
-- the unbounded functional comes from a left inverse of the coordinate embedding of finitely supported sequences.
open Set Filter Topology OMA.S_mo_473306 Function
theorem OMA.solution : type_of% @OMA.S_mo_473306.main := by
  refine ⟨fun 𝕜 E F _ _ _ _ _ _ T => (fun O => ⟨⟨fun h g c m => by
      borelize Bits
      exact (isClosed_le (h.comp c).norm continuous_const).measurableSet.baireMeasurableSet, fun h => by_contra fun k => have ⟨v, m, _, c, k⟩ := O k; k (h _ c m)⟩, O, fun h => by_contra fun k => have ⟨v, m, _, c, k⟩ := O k; k (h _)⟩) fun h => ?_, ?_⟩
  · have (n : ℕ) : ∃ x, ‖x‖ ≤ (1/2:ℝ)^n ∧ n < ‖T x‖ := by
      by_contra! k
      exact h (T.clmOfExistsBoundedImage ⟨_, Metric.closedBall_mem_nhds 0 (by positivity : 0 < (1/2:ℝ)^n), (NormedSpace.isVonNBounded_iff 𝕜).2 (isBounded_iff_forall_norm_le.2 ⟨n, by simpa using k⟩)⟩).continuous
    choose v a b using this
    have c n (x : Bits) : ‖summand v n x‖ ≤ (1/2:ℝ)^n := by
      unfold summand
      grind [norm_zero, norm_nonneg]
    have s := summable_geometric_two
    by_contra! H
    choose u o e using fun m => (H v m a (continuous_tsum (fun n => (continuous_of_discreteTopology (f := (if · = true then v n else 0))).comp (continuous_apply n)) s c)).residualEq_isOpen
    let t n : Bits ≃ₜ Bits := ⟨⟨fun x => update x n !x n, fun x => update x n !x n, fun x => by simp, fun x => by simp⟩, by fun_prop, by fun_prop⟩
    have ⟨x, p, q⟩ := (dense_of_mem_residual ((eventually_countable_forall.2 fun m => (e m).mem_iff).and (eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun m => (tendsto_residual_of_isOpenMap (t n).continuous (t n).isOpenMap).eventually (e m).mem_iff))).nonempty
    have ⟨m, l⟩ := exists_nat_ge ‖T (sumBits v x)‖
    have L : Tendsto (t · x) atTop (𝓝 x) := tendsto_pi_nhds.2 fun i => tendsto_const_nhds.congr' ((eventually_ne_atTop i).mono fun n h => by simp [t, h.symm])
    have ⟨n, i, j⟩ := ((L.eventually ((o m).mem_nhds ((p m).1 l))).and (eventually_gt_atTop (2*m))).exists
    have r := (q n m).2 i
    have w := (Summable.of_norm_bounded s (c · x)).hasSum.update n (summand v n (t n x))
    rw [show update (summand v · x) n (summand v n (t n x)) = (summand v · (t n x)) by
      ext i
      by_cases i = n <;> simp_all [summand, t, update_apply]] at w
    rw [level, mem_ofPred, sumBits, w.tsum_eq, map_add] at r
    have := norm_sub_le_of_le r l
    have : (2*m:ℝ) < n := mod_cast j
    cases f : x n <;> simp_all [summand, sumBits, t] <;> linarith [b n]
  · have ⟨g, h⟩ := LinearMap.exists_leftInverse_of_injective (Finsupp.linearCombination ℝ unitVectors) (LinearMap.ker_eq_bot.2 unitVectors.orthonormal.linearIndependent)
    have k (n : ℕ) : (Finsupp.linearCombination ℝ ((↑) : ℕ → ℝ) ∘ₗ g) (unitVectors n) = n := by
      simpa using congr(Finsupp.linearCombination ℝ ((↑) : ℕ → ℝ) ($h (.single n 1)))
    refine ⟨_, k, fun c => ?_⟩
    have ⟨n, i⟩ := exists_nat_gt ‖(⟨_, c⟩ : _ →L[ℝ] ℝ)‖
    have := (⟨_, c⟩ : _ →L[ℝ] ℝ).le_opNorm (unitVectors n)
    rw [unitVectors.orthonormal.norm_eq_one] at this
    simp [-LinearMap.coe_comp, k] at this
    linarith
