import OMAStatements.S_mo_144257

open OMA.S_mo_144257 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_144257.main := by
  intro μ ν p hp
  have hp₀ : 0 ≤ p := by linarith
  let cost (x : ℝ) : ENNReal := ENNReal.ofReal ((2 * |x|) ^ p)
  have hbase : Continuous (fun x : ℝ => 2 * |x|) := by fun_prop
  have hcost : Measurable cost :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_rpow_const hp₀).comp hbase).measurable
  refine iSup_le fun f => iSup_le fun hf => ?_
  have hfst := lintegral_map (μ := joint f) hcost measurable_fst
  have hsnd := lintegral_map (μ := joint f) hcost measurable_snd
  rw [hf.2.2.1] at hfst
  rw [hf.2.2.2.1] at hsnd
  change (∫⁻ z, ENNReal.ofReal (|z.1 - z.2| ^ p) ∂joint f) ≤
    (∫⁻ x, cost x ∂law μ) + (∫⁻ y, cost y ∂law ν)
  have hcostFst : Measurable (fun z : ℝ × ℝ => cost z.1) := hcost.comp measurable_fst
  rw [hfst, hsnd, ← lintegral_add_left (μ := joint f) hcostFst (fun z => cost z.2)]
  refine lintegral_mono fun z => ?_
  have htriangle : |z.1 - z.2| ≤ |z.1| + |z.2| := by
    simpa [sub_eq_add_neg] using (abs_add_le z.1 (-z.2))
  rcases le_total |z.1| |z.2| with h | h
  · have hbound : |z.1 - z.2| ≤ 2 * |z.2| := by linarith
    calc
      ENNReal.ofReal (|z.1 - z.2| ^ p) ≤ cost z.2 :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hbound hp₀)
      _ ≤ cost z.1 + cost z.2 := le_add_self
  · have hbound : |z.1 - z.2| ≤ 2 * |z.1| := by linarith
    calc
      ENNReal.ofReal (|z.1 - z.2| ^ p) ≤ cost z.1 :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) hbound hp₀)
      _ ≤ cost z.1 + cost z.2 := le_self_add
