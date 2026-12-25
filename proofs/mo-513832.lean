import OMAStatements.S_mo_513832
import Mathlib

open Set MeasureTheory OMA.S_mo_513832

-- The boundary has positive length because its projection contains the open projection of a slice of the domain;
-- no chart is needed for that half.
theorem OMA.solution : type_of% @OMA.S_mo_513832.main := by
  intro Ω ⟨x, hx⟩ _ o b s
  have F : (μH[1] : Measure Plane) (frontier Ω) < ⊤ := by
    refine (b.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).measure_lt_top_of_nhdsWithin fun x hx ↦ ?_
    have ⟨U, e, a, b, g, u, v, c, d, _, f⟩ := s x hx
    have ⟨K, k⟩ := ((contDiffOn_euclidean (f := fun t ↦ !₂[t, g t]) (n := 1) (𝕜 := ℝ) (t := Icc a b)).2 (by
      simpa [Fin.forall_fin_two] using ⟨contDiffOn_id, c.of_le (by simp)⟩)).exists_lipschitzOnWith one_ne_zero (convex_Icc a b) isCompact_Icc
    refine ⟨_, inter_mem_nhdsWithin _ (u.mem_nhds v), (measure_mono (t := (fun t ↦ e.symm !₂[t, g t]) '' Icc a b) ?_).trans_lt (((e.symm.lipschitz.comp_lipschitzOnWith k).hausdorffMeasure_image_le zero_le_one).trans_lt ?_)⟩
    · rintro z ⟨h, k⟩
      refine ⟨_, Ioo_subset_Icc_self (d z k), e.symm_apply_eq.2 ?_⟩
      ext i
      fin_cases i <;> simp [(f z k).1 h]
    · simp [ENNReal.mul_lt_top_iff]
  have B : (μH[1] : Measure Plane) (frontier Ω) ≠ 0 := by
    intro h
    have k := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).lipschitz.hausdorffMeasure_image_le zero_le_one (frontier Ω)
    simp [h, hausdorffMeasure_real] at k
    refine ((o.preimage (by fun_prop : Continuous fun r : ℝ ↦ !₂[r, x 1])).measure_pos volume ⟨x 0, ?_⟩).ne' (measure_mono_null (fun r h ↦ ?_) k)
    · rwa [show x = (!₂[x 0, x 1] : Plane) by ext i; fin_cases i <;> rfl] at hx
    have ⟨C, c⟩ := b.exists_norm_le
    let f (t : ℝ) : Plane := !₂[r, t]
    have ⟨t, a⟩ := (nonempty_frontier_iff (s := f ⁻¹' Ω)).2 ⟨⟨x 1, h⟩, fun h ↦ ((le_abs_self (C + 1)).trans ((PiLp.norm_apply_le (f (C + 1)) 1).trans (c _ (h.ge (mem_univ _))))).not_gt (lt_add_one C)⟩
    exact ⟨_, (by fun_prop : Continuous f).frontier_preimage_subset _ a, rfl⟩
  have : IsFiniteMeasure (interiorArea Ω) := ⟨by simpa [interiorArea] using b.measure_lt_top⟩
  have : IsFiniteMeasure (boundaryLength Ω) := ⟨by simpa [boundaryLength] using F⟩
  let m := interiorArea Ω + boundaryLength Ω
  have : NullSingletonClass (μH[1] : Measure Plane) := Measure.nullSingletonClass_hausdorff _ one_pos
  have p (μ : Measure Plane) [IsFiniteMeasure μ] : HasDensitySplit Ω μ ↔ μ ≪ m := by
    refine ⟨fun ⟨p, q, _, _, h⟩ ↦ .mk fun A a z ↦ ?_, fun h ↦ ⟨_, _, μ.measurable_rnDeriv m, μ.measurable_rnDeriv m, fun A a ↦ ?_⟩⟩
    · simp [m, interiorArea, boundaryLength, a] at z
      simp [h A a, setLIntegral_measure_zero, z]
    · have := μ.haveLebesgueDecomposition_of_sigmaFinite m
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ m h, withDensity_apply _ a]
      simp [m, interiorArea, boundaryLength, Measure.restrict_restrict a]
  have q y : m {y} = 0 := by simp [m, interiorArea, boundaryLength]
  have r : m Ω ≠ 0 := by simp [m, interiorArea, (o.measure_pos volume ⟨x, hx⟩).ne']
  have : NeZero m := ⟨fun h ↦ r (by simp [h])⟩
  have h : (m univ)⁻¹ • m ≪ m := Measure.smul_absolutelyContinuous
  refine ⟨fun μ _ _ ↦ ⟨p μ, fun h y _ ↦ (p μ).1 h (q y)⟩, (m univ)⁻¹ • m, inferInstance, h ?_, (p _).2 h, ?_, ?_, fun y _ ↦ h (q y)⟩
  · simp [m, interiorArea, boundaryLength, isClosed_closure.measurableSet.compl]
    simp [(disjoint_compl_left_iff_subset.2 _).inter_eq, subset_closure, frontier_subset_closure]
  · simp [pos_iff_ne_zero, r]
  · simp [pos_iff_ne_zero, m, boundaryLength, B, F.ne]
