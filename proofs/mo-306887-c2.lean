import OMAStatements.S_mo_306887_c2

open MeasureTheory ProbabilityTheory Matrix OMA.S_mo_306887_c2
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

private lemma gamma_pos_ae (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 < x := by
  unfold gammaMeasure
  rw [ae_withDensity_iff (show Measurable (gammaPDF a r) from
    (measurable_gammaPDFReal a r).ennreal_ofReal)]
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
  intro h
  exact lt_of_le_of_ne (le_of_not_gt fun hn => h (gammaPDF_of_neg hn)) hx.symm

private lemma gamma_int {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable id (gammaMeasure a r) := by
  unfold gammaMeasure gammaPDF
  rw [integrable_withDensity_iff (measurable_gammaPDFReal a r).ennreal_ofReal
    (by simp)]
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show -1 < a by linarith) (show (0 : ℝ) < 1 by norm_num) hr
  simp only [Real.rpow_one, neg_mul] at h
  apply ((integrable_indicator_iff measurableSet_Ioi).2
    (h.const_mul (r ^ a / Real.Gamma a))).congr
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
  simp only [id_eq, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr x)]
  rcases lt_or_gt_of_ne hx with hn | hp
  · simp [Set.indicator_of_notMem, hn.not_gt, gammaPDFReal, hn.not_ge]
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hp)]
    have he := Real.rpow_add_one hx (a - 1)
    rw [sub_add_cancel] at he
    simp only [gammaPDFReal, if_pos hp.le, he]
    ring

private lemma bound {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ)
    (x : Option (Fin m) → ℝ) (hx : ∀ i, 0 < x i) :
    ‖response A x‖ ≤ x none := by
  let D := diagonal (fun j : Fin m => (((x (some j))⁻¹ : ℝ) : ℂ))
  let B := (x none)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hd : D.PosSemidef := by
    apply PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ ↑(x (some i))⁻¹
    have := hx (some i)
    positivity
  have hb : IsStrictlyPositive B :=
    (PosDef.one.smul (inv_pos.mpr (hx none))).isStrictlyPositive
  have hle : B ≤ A * D * Aᴴ + B :=
    le_add_of_nonneg_left (hd.mul_mul_conjTranspose_same A).nonneg
  have hpos : 0 ≤ response A x :=
    (Matrix.isStrictlyPositive_iff_posDef.mp (hb.of_le hle)).inv.posSemidef.nonneg
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (hx none).le hpos).mpr
  have hbi : B⁻¹ = x none • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    apply Matrix.inv_eq_left_inv
    simp [B, smul_smul, (hx none).ne']
  rw [Algebra.algebraMap_eq_smul_one, ← hbi]
  unfold response
  rw [Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_eq_ringInverse]
  exact CStarAlgebra.ringInverse_le_ringInverse hle hb

set_option maxHeartbeats 400000 in
theorem OMA.solution : type_of% @OMA.S_mo_306887_c2.main := by
  intro n m A a r ha hr ν
  borelize (Matrix (Fin n) (Fin n) ℂ)
  have hm : Measurable (response A) := by
    let F := fun y : Option (Fin m) → ℝ =>
      A * diagonal (fun j => (y (some j) : ℂ)) * Aᴴ +
        y none • (1 : Matrix (Fin n) (Fin n) ℂ)
    have hc : Continuous F := by
      unfold F
      apply Continuous.add
      · apply Continuous.matrix_mul
        · apply Continuous.matrix_mul continuous_const
          apply Continuous.matrix_diagonal
          fun_prop
        · exact continuous_const
      · fun_prop
    have hi : Measurable (fun x : Option (Fin m) → ℝ => fun i => (x i)⁻¹) := by
      fun_prop
    have hinv : Measurable (fun y => (F y)⁻¹) := by
      simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
      exact hc.matrix_det.measurable.inv.smul hc.matrix_adjugate.measurable
    let t := fun x : Option (Fin m) → ℝ => fun i => (x i)⁻¹
    have he : response A = (fun y => (F y)⁻¹) ∘ t := by
      funext x
      unfold response
      rw [Function.comp_apply]
    rw [he]
    exact hinv.comp (show Measurable t from hi)
  let μ := fun i => gammaMeasure (a i) (r i)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) :=
    fun i => isProbabilityMeasure_gammaMeasure (ha i) (hr i)
  have hint : Integrable (response A) ν := by
    have hg : Integrable (fun x : Option (Fin m) → ℝ => x none) ν :=
      ((measurePreserving_eval μ none).integrable_comp
        aestronglyMeasurable_id).2 (gamma_int (ha none) (hr none))
    have hp : ∀ᵐ x ∂ν, ∀ i, 0 < x i :=
      ae_all_iff.mpr fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae
        (gamma_pos_ae (a i) (r i))
    exact hg.mono' hm.aestronglyMeasurable (hp.mono fun x hx => bound A x hx)
  refine ⟨hint, ?_⟩
  intro Ω _ P _ X law hind
  have h0 : Integrable (response A ∘ X 0) P := by
    apply (integrable_map_measure hm.aestronglyMeasurable (law 0).aemeasurable).mp
    rwa [(law 0).map_eq]
  have hid (k : ℕ) : IdentDistrib (X k) (X 0) P P :=
    ⟨(law k).aemeasurable, (law 0).aemeasurable, (law k).map_eq.trans (law 0).map_eq.symm⟩
  rw [← (law 0).integral_comp hint.aestronglyMeasurable]
  exact strong_law_ae (fun k => response A ∘ X k) h0
    (fun i j hij => (hind i j hij).comp hm hm) (fun i => (hid i).comp hm)
