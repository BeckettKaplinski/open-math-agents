import OMAStatements.S_mo_484099_c2
open MeasureTheory ProbabilityTheory Set
namespace OMA.S_mo_484099_c2
noncomputable section

/- 两个区间等长。减去边界处的密度后，被积函数在中心区间内非负，在外部非正。 -/
private lemma mass_le (a t : ℝ) (ht : 0 ≤ t) : mass a t ≤ mass 0 t := by
  unfold mass Measure.real
  rw [gaussianReal_apply_eq_integral _ one_ne_zero,
      gaussianReal_apply_eq_integral _ one_ne_zero, sub_zero, sub_zero]
  apply ENNReal.toReal_mono (by finiteness)
  apply ENNReal.ofReal_le_ofReal
  let f := gaussianPDFReal 0 1
  have dec : ∀ u v : ℝ, |u| ≤ |v| → f v ≤ f u := by
    intro u v huv
    simp only [f, gaussianPDFReal, sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact neg_le_neg (sq_le_sq.mpr huv)
  have hi (b c : ℝ) : Integrable ((Icc b c).indicator (fun y => f y - f t)) := by
    apply (integrable_indicator_iff measurableSet_Icc).2
    exact (integrable_gaussianPDFReal _ _).integrableOn.sub
      (integrableOn_const (measure_Icc_lt_top.ne))
  have h := integral_mono (hi (-t-a) (t-a)) (hi (-t) t) (by
    intro y
    simp only [indicator]
    split_ifs with h₁ h₂ h₃
    · exact le_rfl
    · exact sub_nonpos.mpr (dec t y (by rw [abs_of_nonneg ht]; exact le_of_not_ge (fun h => h₂ (abs_le.mp h))))
    · exact sub_nonneg.mpr (dec y t (by rw [abs_of_nonneg ht]; exact abs_le.mpr h₃))
    · exact le_rfl)
  have calcInt (b c : ℝ) :
      (∫ y, (Icc b c).indicator (fun y => f y - f t) y) =
      (∫ y in Icc b c, f y) - max (c-b) 0 * f t := by
    rw [integral_indicator measurableSet_Icc, integral_sub
      (integrable_gaussianPDFReal _ _).integrableOn (integrableOn_const measure_Icc_lt_top.ne),
      setIntegral_const, smul_eq_mul]
    rw [Real.volume_real_Icc]
  rw [calcInt, calcInt, show t-a-(-t-a) = t- -t by ring] at h
  exact (sub_le_sub_iff_right _).mp h

/- 令 P 为乘积，S 为各项损失之和。归纳证明 P(1+S) ≤ 1 和 1-P ≤ S，
再按 P 与 1/2 的大小关系得到截断和的下界估计。 -/
private lemma prod_bound {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, p i ≤ 1) (s : Finset (Fin n)) :
    min 1 (∑ i ∈ s, (1 - p i)) ≤ 2 * (1 - ∏ i ∈ s, p i) ∧
    1 - ∏ i ∈ s, p i ≤ min 1 (∑ i ∈ s, (1 - p i)) := by
  have aux : (∏ i ∈ s, p i) * (1 + ∑ i ∈ s, (1 - p i)) ≤ 1 ∧
      1 - ∏ i ∈ s, p i ≤ ∑ i ∈ s, (1 - p i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hs : 0 ≤ ∑ j ∈ s, (1 - p j) :=
        Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hq j)
      have hprod := Finset.prod_nonneg (s := s) (fun j _ => hp j)
      constructor
      · refine le_trans ?_ ih.1
        rw [mul_assoc, mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ hprod
        nlinarith [sq_nonneg (1 - p i), mul_nonneg (sub_nonneg.mpr (hq i)) hs]
      · nlinarith [mul_le_mul_of_nonneg_left ih.2 (hp i),
          mul_le_mul_of_nonneg_right (hq i) hs]
  have hprod := Finset.prod_nonneg (s := s) (fun j _ => hp j)
  constructor
  · rcases le_total (∏ i ∈ s, p i) (1/2) with h|h
    · exact (min_le_left _ _).trans (by linarith)
    · have hs : 0 ≤ ∑ j ∈ s, (1 - p j) :=
        Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hq j)
      exact (min_le_right _ _).trans (by nlinarith [aux.1])
  · exact le_min (by linarith) aux.2

variable {n : ℕ}

private instance gaussProb : IsProbabilityMeasure (gauss n) := by
  unfold gauss
  infer_instance

private def tail (x : Fin n → ℝ) (t : ℝ) :=
  (gauss n).real {z | t < ‖x + z‖}

private lemma tail_eq (x : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    tail x t = 1 - ∏ i, mass (x i) t := by
  have he : {z | t < ‖x + z‖} = {z | ‖x + z‖ ≤ t}ᶜ := by
    ext z
    simp
  have hb : {z | ‖x + z‖ ≤ t} = Set.pi univ (fun i => Icc (-t - x i) (t - x i)) := by
    ext z
    simp only [mem_ofPred_eq, pi_norm_le_iff_of_nonneg ht, Pi.add_apply, Real.norm_eq_abs,
      abs_le, Set.mem_pi, mem_univ, forall_const, mem_Icc]
    exact forall_congr' fun i => by constructor <;> intro h <;> constructor <;> linarith
  unfold tail
  rw [he, measureReal_compl (measurableSet_le (by fun_prop) measurable_const),
    probReal_univ, hb, Measure.real_def, gauss, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma norm_int (x : Fin n → ℝ) :
    Integrable (fun z => ‖x + z‖) (gauss n) := by
  have h : Integrable (fun z => z) (gauss n) := by
    apply Integrable.of_eval
    intro i
    unfold gauss
    exact integrable_eval (i := i) (memLp_one_iff_integrable.mp
      (memLp_id_gaussianReal' 1 (by simp)))
  exact ((integrable_const x).add h).norm

private lemma tail_int (x : Fin n → ℝ) : IntegrableOn (tail x) (Ioi 0) := by
  have h := norm_int x
  apply integrable_toReal_of_lintegral_ne_top
    (f := fun t : ℝ => gauss n {z | t < ‖x + z‖})
  · apply Measurable.aemeasurable
    exact Antitone.measurable (fun _ _ hst => measure_mono fun _ hz => lt_of_le_of_lt hst hz)
  · rw [← lintegral_eq_lintegral_meas_lt (gauss n)
      (ae_of_all _ fun z => norm_nonneg (x + z)) h.aemeasurable]
    exact h.lintegral_lt_top.ne

private def weight (x : Fin n → ℝ) (t : ℝ) :=
  mass 0 t ^ n * min 1 (∑ i, (1 - mass (x i) t / mass 0 t))

private lemma compare_weight (x : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ weight x t ∧ weight x t ≤ 2 * (tail x t - tail (0 : Fin n → ℝ) t) ∧
    tail x t - tail (0 : Fin n → ℝ) t ≤ weight x t := by
  let p := fun i => mass (x i) t / mass 0 t
  have hn (a : ℝ) : 0 ≤ mass a t := measureReal_nonneg
  have hp (i) : 0 ≤ p i := div_nonneg (hn _) (hn _)
  have hq (i) : p i ≤ 1 := by
    rcases (hn 0).eq_or_lt with h|h
    · simp [p, ← h]
    · exact (div_le_one h).mpr (mass_le _ _ ht)
  have hm (i) : mass (x i) t = mass 0 t * p i := by
    rcases (hn 0).eq_or_lt with h|h
    · rw [← h, zero_mul]
      exact le_antisymm ((mass_le _ _ ht).trans h.ge) (hn _)
    · exact (mul_div_cancel₀ _ h.ne').symm
  have he : tail x t - tail (0 : Fin n → ℝ) t = mass 0 t ^ n * (1 - ∏ i, p i) := by
    rw [tail_eq x t ht, tail_eq (0 : Fin n → ℝ) t ht]
    simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [he]
  have hw := pow_nonneg (hn 0) n
  obtain ⟨h₁, h₂⟩ := prod_bound p hp hq Finset.univ
  refine ⟨mul_nonneg hw (le_min zero_le_one (Finset.sum_nonneg fun i _ =>
    sub_nonneg.mpr (hq i))), ?_, mul_le_mul_of_nonneg_left h₂ hw⟩
  rw [mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left h₁ hw

/- 对两个可积范数分别使用尾积分公式，再相减。 -/
private lemma formula (x : Fin n → ℝ) :
    F x = ∫ t in Ioi (0 : ℝ), (tail x t - tail (0 : Fin n → ℝ) t) := by
  have hz : Integrable (fun z => ‖z‖) (gauss n) := by simpa using norm_int (0 : Fin n → ℝ)
  rw [F, integral_sub (norm_int x) hz, integral_sub (tail_int x) (tail_int (0 : Fin n → ℝ)),
    (norm_int x).integral_eq_integral_meas_lt (ae_of_all _ fun _ => norm_nonneg _),
    hz.integral_eq_integral_meas_lt (ae_of_all _ fun _ => norm_nonneg _)]
  simp [tail]

private lemma bounds (x : Fin n → ℝ) : estimate x / 2 ≤ F x ∧ F x ≤ estimate x := by
  have hm (a : ℝ) : Measurable (mass a) := by
    apply Monotone.measurable
    intro s t h
    exact measureReal_mono (Icc_subset_Icc (by linarith) (by linarith))
  have hw : Measurable (weight x) := by
    unfold weight
    fun_prop
  have hd : IntegrableOn (fun t => tail x t - tail (0 : Fin n → ℝ) t) (Ioi 0) :=
    (tail_int x).sub (tail_int (0 : Fin n → ℝ))
  have hu := hd.integrable.const_mul (2 : ℝ)
  have hi : IntegrableOn (weight x) (Ioi 0) := by
    apply hu.mono' hw.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨hn, hl, _⟩ := compare_weight x t (le_of_lt ht)
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hl
  rw [formula]
  change (∫ t in Ioi (0 : ℝ), weight x t) / 2 ≤ _ ∧ _ ≤ ∫ t in Ioi (0 : ℝ), weight x t
  constructor
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm, ← integral_const_mul]
    exact setIntegral_mono_on hi hu measurableSet_Ioi fun t ht =>
      (compare_weight x t (le_of_lt ht)).2.1
  · exact setIntegral_mono_on hd hi measurableSet_Ioi fun t ht =>
      (compare_weight x t (le_of_lt ht)).2.2

end
end OMA.S_mo_484099_c2

theorem OMA.solution : type_of% @OMA.S_mo_484099_c2.main := by
  intro n x
  exact OMA.S_mo_484099_c2.bounds x
