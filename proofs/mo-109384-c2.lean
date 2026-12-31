import OMAStatements.S_mo_109384_c2

open OMA.S_mo_109384_c2 MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical

namespace OMA
noncomputable section

private def mu : Measure (Fin 4) := (4 : ℝ≥0∞)⁻¹ •
  (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
private def a : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 16 + Measure.dirac (-22))
private def b : Measure ℝ := Measure.dirac 0
private def x : ℕ → Fin 4 → ℝ
  | 0, w => if w.val < 2 then 16 else -22
  | 1, w => match w.val with
    | 0 => 16
    | 2 => -22
    | _ => 0
  | _ + 2, _ => 0
private def lab (i : ℕ) (w : Fin 4) : Bool := decide (x i w ≠ 0)
private def t (w : Fin 4) : ℕ := if w.val < 2 then 2 else 1

private theorem hx (i : ℕ) : Measurable (x i) := Measurable.of_discrete
private theorem hl (i : ℕ) : Measurable (lab i) := Measurable.of_discrete
private theorem mu_prob : IsProbabilityMeasure mu := by
  constructor
  norm_num [mu, Measure.dirac_apply_of_mem]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add]
  norm_num
private theorem a_prob : IsProbabilityMeasure a := by
  constructor
  norm_num [a, Measure.dirac_apply_of_mem]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add]
  norm_num
private theorem b_prob : IsProbabilityMeasure b := by
  unfold b
  infer_instance

private theorem ev (s : Set (Fin 4)) :
    mu s = (4 : ℝ≥0∞)⁻¹ *
      ((if 0 ∈ s then 1 else 0) + (if 1 ∈ s then 1 else 0) +
       (if 2 ∈ s then 1 else 0) + (if 3 ∈ s then 1 else 0)) := by
  rw [mu, Measure.smul_apply, smul_eq_mul]
  simp [Measure.dirac_apply' _ (show MeasurableSet s from MeasurableSet.of_discrete), Set.indicator]

private theorem ia : ∫ z, z ∂a = -3 := by
  unfold a
  rw [integral_smul_measure, integral_add_measure
    (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  norm_num [integral_dirac, smul_eq_mul]

private theorem ib : ∫ z, z ∂b = 0 := by simp [b]

private theorem em (f : Fin 4 → ℝ) :
    ∫ w, f w ∂mu = (f 0 + f 1 + f 2 + f 3) / 4 := by
  unfold mu
  have H (w : Fin 4) : Integrable f (Measure.dirac w) := integrable_dirac (by finiteness)
  rw [integral_smul_measure, integral_add_measure (((H 0).add_measure (H 1)).add_measure (H 2)) (H 3),
    integral_add_measure ((H 0).add_measure (H 1)) (H 2), integral_add_measure (H 0) (H 1)]
  norm_num [integral_dirac, smul_eq_mul]
  <;> ring

private theorem laws (d : Bool) : ClassLaw mu x lab d (if d then a else b) := by
  classical
  intro i s hs
  cases d <;> rcases i with (_ | _ | i) <;>
    by_cases hp : (16 : ℝ) ∈ s <;> by_cases hn : (-22 : ℝ) ∈ s <;>
    by_cases hz : (0 : ℝ) ∈ s <;>
    norm_num [ev, a, b, Measure.dirac_apply', hs, Set.indicator, lab, x, hp, hn, hz] <;>
    first | rfl | (apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
                   norm_num [ENNReal.toReal_mul]
                   <;> simp (disch := finiteness) only [ENNReal.toReal_add]
                   <;> norm_num)

private theorem counter :
    Setting mu x lab t a b 22 := by
  letI := mu_prob
  have hd : mu {w | 0 < x 0 w} = 2⁻¹ := by
    norm_num [ev, x]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [x, ENNReal.toReal_mul, ENNReal.toReal_add]
  have he : mu {w | 0 < x 1 w} = 4⁻¹ := by norm_num [ev, x]
  have hf : mu ({w | 0 < x 0 w} ∩ {w | 0 < x 1 w}) = 4⁻¹ := by
    norm_num [ev, x]
  refine ⟨hx, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, laws true, laws false, ?_, ?_, ?_⟩
  · intro i w
    rcases i with (_ | _ | i) <;> fin_cases w <;> norm_num [x]
  · intro h
    have hh := (h.indepFun (show (0 : ℕ) ≠ 1 by decide)).measure_inter_preimage_eq_mul
      (Ioi 0) (Ioi 0) measurableSet_Ioi measurableSet_Ioi
    change mu ({w | 0 < x 0 w} ∩ {w | 0 < x 1 w}) = _ at hh
    change _ = mu {w | 0 < x 0 w} * mu {w | 0 < x 1 w} at hh
    rw [hf, hd, he] at hh
    have hh' := congrArg ENNReal.toReal hh
    norm_num [ENNReal.toReal_mul] at hh'
  · refine ⟨0, 1, fun h => ?_⟩
    have hh := congrArg (fun m : Measure ℝ => m (Ioi 0)) h
    rw [Measure.map_apply (hx _) measurableSet_Ioi, Measure.map_apply (hx _) measurableSet_Ioi] at hh
    change mu {w | 0 < x 0 w} = mu {w | 0 < x 1 w} at hh
    rw [hd, he] at hh
    have hh' := congrArg ENNReal.toReal hh
    norm_num at hh'
  · intro j
    rcases j with (_ | _ | j)
    · convert MeasurableSet.empty using 1
      ext w
      fin_cases w <;> simp [t]
    · have hm : Measurable[(past x hx) 1] (x 0) :=
        (Filtration.stronglyAdapted_natural (u := observed x) _ 1).measurable
      convert hm (measurableSet_Iio (a := (0 : ℝ))) using 1
      ext w
      fin_cases w <;> norm_num [x, t]
    · convert MeasurableSet.univ using 1
      ext w
      change ((t w : ℕ) : WithTop ℕ) ≤ ((j + 2 : ℕ) : WithTop ℕ) ↔ True
      simp only [WithTop.coe_le_coe, iff_true]
      have ht : t w ≤ 2 := by fin_cases w <;> decide
      have hj : t w ≤ j + 2 := ht.trans (by omega)
      first | exact WithTop.coe_le_coe.mpr hj | exact_mod_cast hj
  · exact (integrable_const (2 : ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
      (ae_of_all _ fun w => by fin_cases w <;> norm_num [t])
  · intro j s hs
    rcases j with (_ | _ | _ | j)
    · simp [measure_univ]
    · simp [show {w | 1 ≤ t w} = univ by ext w; fin_cases w <;> decide]
    · have h : (fun w k => x (2 + k) w) = fun _ _ => 0 := by
        funext w k
        rw [Nat.add_comm]
        rfl
      rw [h]
      by_cases hm : (fun _ : ℕ => (0 : ℝ)) ∈ s <;> simp [preimage, hm]
    · have h : {w | j + 3 ≤ t w} = ∅ := by
        ext w
        fin_cases w <;> simp [t] <;> omega
      rw [h]
      simp
  · intro h
    have ha := ia
    rw [h, ib] at ha
    norm_num at ha
  · rw [ia]
    norm_num
  · rw [ib]
    norm_num
  · intro w
    fin_cases w <;> norm_num [labeledCount, t, lab, x, Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton]

private theorem formula {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (label : ℕ → Ω → Bool)
    (T : Ω → ℕ) (lawA lawB : Measure ℝ) (c : ℝ)
    (hX : ∀ i, Measurable (X i)) (hL : ∀ i, Measurable (label i)) (hT : Measurable T)
    (hC : ∀ i w, |X i w| ≤ c) (hI : Integrable (fun w => (T w : ℝ)) μ)
    (hA : RunningClassLaw μ X label T true lawA)
    (hB : RunningClassLaw μ X label T false lawB) :
    (∫ w, stoppedSum X T w ∂μ =
      (∫ w, (labeledCount label T true w : ℝ) ∂μ) * (∫ z, z ∂lawA) +
      (∫ w, (labeledCount label T false w : ℝ) ∂μ) * (∫ z, z ∂lawB)) ∧
    (∫ z, z ∂lawA < -2 → ∫ z, z ∂lawB < 1 →
      (∀ᵐ w ∂μ, labeledCount label T false w ≤ labeledCount label T true w) →
      0 < ∫ w, (T w : ℝ) ∂μ →
      ∫ w, stoppedSum X T w ∂μ < -(∫ w, (T w : ℝ) ∂μ) / 2) := by
  classical
  let m (d : Bool) := ∫ z, z ∂(if d then lawA else lawB)
  let S (i : ℕ) (d : Bool) := {w | i < T w ∧ label i w = d}
  have hs (i d) : MeasurableSet (S i d) :=
    (measurableSet_lt measurable_const hT).inter (measurableSet_eq_fun (hL i) measurable_const)
  have hi (i d) : ∫ w in S i d, X i w ∂μ = μ.real (S i d) * m d := by
    have H : (μ.restrict (S i d)).map (X i) = μ (S i d) • (if d then lawA else lawB) := by
      ext U hU
      rw [Measure.map_apply (hX i) hU, Measure.restrict_apply ((hX i) hU), Measure.smul_apply]
      rw [inter_comm]
      cases d
      · exact hB i U hU
      · exact hA i U hU
    change ∫ w, id (X i w) ∂(μ.restrict (S i d)) = _
    rw [← integral_map (hX i).aemeasurable aestronglyMeasurable_id, H, integral_smul_measure]
    rfl
  let Y (i : ℕ) (w : Ω) := X i w - m (label i w)
  have hY (i) : Measurable (Y i) :=
    (hX i).sub ((show Measurable m from Measurable.of_discrete).comp (hL i))
  let C := |c| + |m true| + |m false|
  have hbound (i w) : |Y i w| ≤ C := by
    have H := abs_sub (X i w) (m (label i w))
    have hc := hC i w
    have hp := le_abs_self c
    have ha := abs_nonneg (m true)
    have hb := abs_nonneg (m false)
    cases h : label i w <;> rw [h] at H <;> change |X i w - m (label i w)| ≤ C <;>
      rw [h] <;> dsimp [C] <;> linarith
  let Z (i : ℕ) := {w | i < T w}.indicator (Y i)
  have hZ (i) : Measurable (Z i) := (hY i).indicator (measurableSet_lt measurable_const hT)
  have hz (i) : ∫ w, Z i w ∂μ = 0 := by
    have he : Z i = (S i true).indicator (Y i) + (S i false).indicator (Y i) := by
      funext w
      by_cases ht : i < T w <;> cases hd : label i w <;> simp [Z, S, ht, hd, Pi.add_apply]
    have hYi (d : Bool) : Integrable (Y i) (μ.restrict (S i d)) :=
      (integrable_const C).mono' (hY i).aestronglyMeasurable
        (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hbound i w)
    have hzero (d : Bool) : ∫ w in S i d, Y i w ∂μ = 0 := by
      have heq : ∫ w in S i d, Y i w ∂μ = ∫ w in S i d, (X i w - m d) ∂μ :=
        setIntegral_congr_fun (hs i d) fun w hw => by simp [Y, (show i < T w ∧ label i w = d from hw).2]
      rw [heq, integral_sub, hi, integral_const, measureReal_restrict_apply_univ, smul_eq_mul, sub_self]
      · exact (integrable_const c).mono' (hX i).aestronglyMeasurable
          (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using hC i w)
      · exact integrable_const _
    rw [he]
    simp only [Pi.add_apply]
    rw [integral_add, integral_indicator (hs i true), integral_indicator (hs i false),
      hzero, hzero, add_zero]
    all_goals exact (integrable_indicator_iff (hs i _)).2 (hYi _)
  let F (n : ℕ) (w : Ω) := ∑ i ∈ Finset.range n, Z i w
  have hF (n) : Measurable (F n) := Finset.measurable_sum _ fun i _ => hZ i
  have hlim (w) : Filter.Tendsto (fun n => F n w) Filter.atTop
      (nhds (F (T w) w)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop (T w)] with n hn
    apply Finset.sum_subset (Finset.range_subset_range.mpr hn)
    intro i _ hi'
    have ht : ¬ i < T w := fun h => hi' (Finset.mem_range.mpr h)
    simp [Z, ht]
  have hdom (n w) : ‖F n w‖ ≤ (T w : ℝ) * C := by
    have he : F n w = ∑ i ∈ Finset.range (min n (T w)), Y i w := by
      simp only [F, Z, Set.indicator, mem_setOf_eq]
      rw [← Finset.sum_filter]
      rw [show (Finset.range n).filter (fun i => i < T w) = Finset.range (min n (T w)) by
        ext i
        simp [lt_min_iff]]
    rw [he]
    calc
      ‖_‖ ≤ ∑ i ∈ Finset.range (min n (T w)), ‖Y i w‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range (min n (T w)), C :=
        Finset.sum_le_sum fun i _ => by simpa [Real.norm_eq_abs] using hbound i w
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right n (T w)) (by positivity)
  have hInt : ∫ w, F (T w) w ∂μ = 0 := by
    have hconv := tendsto_integral_of_dominated_convergence
      (fun w => (T w : ℝ) * C) (fun n => (hF n).aestronglyMeasurable)
      (hI.mul_const C) (fun n => ae_of_all _ (hdom n)) (ae_of_all _ hlim)
    have hzero (n) : ∫ w, F n w ∂μ = 0 := by
      rw [integral_finset_sum]
      · simp [hz]
      · intro i _
        exact (integrable_const C).mono' (hZ i).aestronglyMeasurable
          (ae_of_all _ fun w => by
            by_cases ht : i < T w <;> simp [Z, ht, Real.norm_eq_abs, hbound, C] <;> positivity)
    have hconv' : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop
        (nhds (∫ w, F (T w) w ∂μ)) := by simpa only [hzero] using hconv
    exact tendsto_nhds_unique hconv' tendsto_const_nhds
  let N (d : Bool) (w : Ω) := (labeledCount label T d w : ℝ)
  have hn (d w) : N d w = ∑ i ∈ Finset.range (T w), (if label i w = d then 1 else 0 : ℝ) := by
    simp [N, labeledCount, Finset.sum_filter]
  have hnm (d) : Measurable (N d) := by
    have hm : Measurable (fun p : Ω × ℕ =>
        ∑ i ∈ Finset.range p.2, (if label i p.1 = d then 1 else 0 : ℝ)) := by
      apply measurable_from_prod_countable_left
      intro n
      change Measurable (fun w => ∑ i ∈ Finset.range n, (if label i w = d then 1 else 0 : ℝ))
      apply Finset.measurable_sum
      intro i _
      exact Measurable.ite (measurableSet_eq_fun (hL i) measurable_const) measurable_const measurable_const
    have he : N d = fun w => ∑ i ∈ Finset.range (T w), (if label i w = d then 1 else 0 : ℝ) :=
      funext (hn d)
    rw [he]
    exact hm.comp (measurable_id.prodMk hT)
  have hni (d) : Integrable (N d) μ := by
    apply hI.mono' (hnm d).aestronglyMeasurable
    apply ae_of_all
    intro w
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change ((labeledCount label T d w : ℕ) : ℝ) ≤ _
    exact_mod_cast (Finset.card_filter_le (s := Finset.range (T w)) (p := fun i => label i w = d)).trans_eq
      (Finset.card_range (T w))
  have hpart (w) : N true w + N false w = T w := by
    rw [hn, hn, ← Finset.sum_add_distrib]
    simp only [show ∀ i, (if label i w = true then (1 : ℝ) else 0) +
      (if label i w = false then 1 else 0) = 1 by intro i; cases label i w <;> simp]
    simp
  have hid (w) : stoppedSum X T w = F (T w) w + N true w * m true + N false w * m false := by
    rw [hn, hn, Finset.sum_mul, Finset.sum_mul]
    unfold stoppedSum F
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi'
    have ht := Finset.mem_range.mp hi'
    cases hd : label i w <;> simp [Z, Y, ht, hd] <;> ring
  have hFi : Integrable (fun w => F (T w) w) μ := by
    exact (hI.mul_const C).mono'
      (aestronglyMeasurable_of_tendsto_ae Filter.atTop
        (fun n => (hF n).aestronglyMeasurable) (ae_of_all _ hlim))
      (ae_of_all _ fun w => hdom (T w) w)
  have heq : ∫ w, stoppedSum X T w ∂μ =
      (∫ w, N true w ∂μ) * m true + (∫ w, N false w ∂μ) * m false := by
    simp_rw [hid]
    have h1 := integral_add hFi ((hni true).mul_const (m true))
    have h2 := integral_add (hFi.add ((hni true).mul_const (m true))) ((hni false).mul_const (m false))
    simp only [Pi.add_apply] at h1 h2
    rw [h2, h1, hInt, zero_add, integral_mul_const, integral_mul_const]
  refine ⟨heq, fun ha hb hbal ht => ?_⟩
  have hle : ∫ w, N false w ∂μ ≤ ∫ w, N true w ∂μ :=
    integral_mono_ae (hni _) (hni _) (hbal.mono fun w hw => by dsimp [N]; exact_mod_cast hw)
  have hpos : 0 ≤ ∫ w, N false w ∂μ := integral_nonneg fun w => by positivity
  have htot : (∫ w, N true w ∂μ) + (∫ w, N false w ∂μ) = ∫ w, (T w : ℝ) ∂μ := by
    rw [← integral_add (hni _) (hni _)]
    simp_rw [hpart]
  have hapos : 0 < ∫ w, N true w ∂μ := by linarith
  change m true < -2 at ha
  change m false < 1 at hb
  rw [heq, ← htot]
  nlinarith [mul_lt_mul_of_pos_left ha hapos, mul_le_mul_of_nonneg_left hb.le hpos]

end
end OMA

open OMA
theorem OMA.solution : type_of% @OMA.S_mo_109384_c2.main := by
  letI := mu_prob
  refine ⟨?_, formula⟩
  refine ⟨Fin 4, inferInstance, mu, mu_prob, x, lab, t, a, b, a_prob, b_prob, 22,
    counter, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    fin_cases w <;> decide
  · rw [em]
    norm_num [stoppedSum, x, t, Finset.sum_range_succ]
  · rw [em]
    norm_num [t]
  · rw [ia, ib, em]
    norm_num [labeledCount, lab, x, t, Finset.range_add_one, Finset.filter_insert, Finset.filter_singleton]
  · classical
    refine ⟨1, ?_, ?_⟩ <;> norm_num [ev, lab, x]
  · intro i
    exact ⟨fun f => decide (f i ≠ 0),
      measurable_to_bool (by
        have hm : Measurable (fun f : ℕ → ℝ => f i) := measurable_pi_apply i
        simpa [Set.preimage] using hm (measurableSet_singleton (0 : ℝ)).compl),
      fun _ => rfl⟩
  · classical
    intro h
    have H := h.measure_inter_eq_mul
    have HH := congrArg ENNReal.toReal H
    norm_num [ev, t, x, ENNReal.toReal_mul, ENNReal.toReal_add] at HH

