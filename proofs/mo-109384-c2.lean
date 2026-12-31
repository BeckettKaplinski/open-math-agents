import OMAStatements.S_mo_109384_c2


namespace OMA109384
open MeasureTheory ProbabilityTheory OMA.S_mo_109384_c2

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → ℝ} {label : ℕ → Ω → Bool} {T : Ω → ℕ} {c : ℝ}

/-- `X i` is a term of type `b`. -/
def ev (label : ℕ → Ω → Bool) (T : Ω → ℕ) (b : Bool) (i : ℕ) : Set Ω := {ω | i < T ω ∧ label i ω = b}

lemma ev_meas (hl : ∀ i, Measurable (label i)) (hT : Measurable T) (b : Bool) (i : ℕ) :
    MeasurableSet (ev label T b i) :=
  (measurableSet_lt measurable_const hT).inter (hl i (measurableSet_singleton b))

/-- One term of type `b`. -/
lemma term_int (hX : ∀ i, Measurable (X i)) (hl : ∀ i, Measurable (label i)) (hT : Measurable T)
    {b : Bool} {ν : Measure ℝ} (h : RunningClassLaw μ X label T b ν) (i : ℕ) :
    ∫ ω, (ev label T b i).indicator (X i) ω ∂μ = μ.real (ev label T b i) * ∫ x, x ∂ν := by
  have hm := ev_meas hl hT b i
  rw [integral_indicator hm]
  have h1 : (μ.restrict (ev label T b i)).map (X i) = μ (ev label T b i) • ν := by
    ext s hs
    rw [Measure.map_apply (hX i) hs, Measure.restrict_apply (hX i hs), Measure.smul_apply, smul_eq_mul]
    have := h i s hs
    rw [Set.inter_comm]
    exact this
  have h2 := integral_map (μ := μ.restrict (ev label T b i)) (φ := X i) (hX i).aemeasurable
    (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
  rw [← h2, h1, integral_smul_measure, smul_eq_mul]
  rfl

lemma sum_ind (f : ℕ → Ω → ℝ) (b : Bool) (ω : Ω) :
    HasSum (fun i => (ev label T b i).indicator (f i) ω)
      (∑ i ∈ (Finset.range (T ω)).filter (fun i => label i ω = b), f i ω) := by
  have h1 : ∑ i ∈ (Finset.range (T ω)).filter (fun i => label i ω = b), f i ω =
      ∑ i ∈ Finset.range (T ω), (ev label T b i).indicator (f i) ω := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    by_cases h : label i ω = b
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ ev label T b i from ⟨this, h⟩)]
    · rw [if_neg h, Set.indicator_of_notMem (fun hc : ω ∈ ev label T b i => h hc.2)]
  rw [h1]
  refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
  exact Set.indicator_of_notMem (fun hc : ω ∈ ev label T b i => hi (Finset.mem_range.2 hc.1)) _

lemma sum_prob (hl : ∀ i, Measurable (label i)) (hT : Measurable T)
    (hi : Integrable (fun ω => (T ω : ℝ)) μ) (b : Bool) :
    Summable fun i => μ.real (ev label T b i) := by
  refine summable_of_sum_range_le (c := ∫ ω, (T ω : ℝ) ∂μ) (fun i => measureReal_nonneg) fun n => ?_
  have h1 : ∀ i, μ.real (ev label T b i) = ∫ ω, (ev label T b i).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
    intro i; rw [integral_indicator (ev_meas hl hT b i)]; simp
  have h2 : ∀ i, Integrable ((ev label T b i).indicator (fun _ => (1 : ℝ))) μ := fun i =>
    (integrable_const _).indicator (ev_meas hl hT b i)
  simp_rw [h1]
  rw [← integral_finsetSum _ (fun i _ => h2 i)]
  refine integral_mono (integrable_finsetSum _ fun i _ => h2 i) hi fun ω => ?_
  have h3 := sum_ind (label := label) (T := T) (fun _ _ => (1 : ℝ)) b ω
  have h4 := sum_le_hasSum (Finset.range n)
    (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω) h3
  refine h4.trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- The integral of the sum of the terms of type `b`. -/
lemma part (hl : ∀ i, Measurable (label i)) (hT : Measurable T)
    (hi : Integrable (fun ω => (T ω : ℝ)) μ) (b : Bool) (f : ℕ → Ω → ℝ) (hf : ∀ i, Measurable (f i))
    (hb : ∀ i ω, |f i ω| ≤ c) :
    HasSum (fun i => ∫ ω, (ev label T b i).indicator (f i) ω ∂μ)
      (∫ ω, ∑ i ∈ (Finset.range (T ω)).filter (fun i => label i ω = b), f i ω ∂μ) := by
  have h1 : ∀ i, Integrable ((ev label T b i).indicator (f i)) μ := fun i =>
    (Integrable.of_bound (hf i).aestronglyMeasurable c
      (Filter.Eventually.of_forall fun ω => hb i ω)).indicator (ev_meas hl hT b i)
  have h2 : Summable fun i => ∫ ω, ‖(ev label T b i).indicator (f i) ω‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun ω => norm_nonneg _) (fun i => ?_)
      ((sum_prob (μ := μ) hl hT hi b).mul_left c)
    have h3 : ∫ ω, (ev label T b i).indicator (fun _ => c) ω ∂μ = c * μ.real (ev label T b i) := by
      rw [integral_indicator (ev_meas hl hT b i)]; simp [mul_comm]
    rw [← h3]
    refine integral_mono (h1 i).norm ((integrable_const _).indicator (ev_meas hl hT b i)) fun ω => ?_
    by_cases h : ω ∈ ev label T b i
    · simp only [Set.indicator_of_mem h]; exact hb i ω
    · simp only [Set.indicator_of_notMem h, norm_zero]; exact le_rfl
  have h4 := hasSum_integral_of_summable_integral_norm h1 h2
  have h5 : (fun ω => ∑' i, (ev label T b i).indicator (f i) ω) =
      fun ω => ∑ i ∈ (Finset.range (T ω)).filter (fun i => label i ω = b), f i ω :=
    funext fun ω => (sum_ind f b ω).tsum_eq
  rwa [h5] at h4

lemma part_law (hX : ∀ i, Measurable (X i)) (hl : ∀ i, Measurable (label i)) (hT : Measurable T)
    (hb : ∀ i ω, |X i ω| ≤ c) (hi : Integrable (fun ω => (T ω : ℝ)) μ)
    {b : Bool} {ν : Measure ℝ} (h : RunningClassLaw μ X label T b ν) :
    ∫ ω, ∑ i ∈ (Finset.range (T ω)).filter (fun i => label i ω = b), X i ω ∂μ =
      (∫ ω, (labeledCount label T b ω : ℝ) ∂μ) * ∫ x, x ∂ν := by
  have h1 := part hl hT hi b X hX hb
  have h2 := part (μ := μ) (c := 1) hl hT hi b (fun _ _ => 1) (fun _ => measurable_const)
    (fun _ _ => by simp)
  have h3 : ∀ i, ∫ ω, (ev label T b i).indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (ev label T b i) := by
    intro i; rw [integral_indicator (ev_meas hl hT b i)]; simp
  simp_rw [h3] at h2
  simp_rw [term_int hX hl hT h] at h1
  have h4 := h1.unique (h2.mul_right _)
  rw [h4]
  congr 2
  ext ω
  simp [labeledCount]

lemma int_part (hX : ∀ i, Measurable (X i)) (hl : ∀ i, Measurable (label i)) (hT : Measurable T)
    (hb : ∀ i ω, |X i ω| ≤ c) (hi : Integrable (fun ω => (T ω : ℝ)) μ) (b : Bool) :
    Integrable (fun ω => ∑ i ∈ (Finset.range (T ω)).filter (fun i => label i ω = b), X i ω) μ := by
  have hm : Measurable (fun ω => ∑ i ∈ (Finset.range (T ω)).filter (fun i => label i ω = b), X i ω) := by
    have h5 : (fun ω => ∑ i ∈ (Finset.range (T ω)).filter (fun i => label i ω = b), X i ω) =
        fun ω => ∑' i, (ev label T b i).indicator (X i) ω :=
      funext fun ω => (sum_ind X b ω).tsum_eq.symm
    refine measurable_of_tendsto_metrizable (f := fun n ω => ∑ i ∈ Finset.range n,
      (ev label T b i).indicator (X i) ω) (fun n => Finset.measurable_fun_sum _ fun i _ =>
        (hX i).indicator (ev_meas hl hT b i)) ?_
    rw [tendsto_pi_nhds]
    exact fun ω => (sum_ind X b ω).tendsto_sum_nat
  refine (hi.mul_const c).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have hc : 0 ≤ c := (abs_nonneg _).trans (hb 0 ω)
  calc ‖∑ i ∈ (Finset.range (T ω)).filter (fun i => label i ω = b), X i ω‖
      ≤ ∑ i ∈ (Finset.range (T ω)).filter (fun i => label i ω = b), c :=
        norm_sum_le_of_le _ fun i _ => hb i ω
    _ = (((Finset.range (T ω)).filter (fun i => label i ω = b)).card : ℝ) * c := by simp
    _ ≤ (T ω : ℝ) * c := by
        gcongr
        exact (Finset.card_filter_le _ _).trans (by simp)

lemma split_sum (f : ℕ → ℝ) (l : ℕ → Bool) (n : ℕ) : ∑ i ∈ Finset.range n, f i =
    ∑ i ∈ (Finset.range n).filter (fun i => l i = true), f i +
      ∑ i ∈ (Finset.range n).filter (fun i => l i = false), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => l i = true)]
  simp

theorem positive (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℕ → Ω → ℝ) (label : ℕ → Ω → Bool) (T : Ω → ℕ) (lawA lawB : Measure ℝ) (c : ℝ)
      (hX : ∀ i, Measurable (X i)) (hl : ∀ i, Measurable (label i)) (hT : Measurable T)
      (hb : ∀ i ω, |X i ω| ≤ c) (hi : Integrable (fun ω => (T ω : ℝ)) μ)
      (hA : RunningClassLaw μ X label T true lawA) (hB : RunningClassLaw μ X label T false lawB) :
      (∫ ω, stoppedSum X T ω ∂μ =
        (∫ ω, (labeledCount label T true ω : ℝ) ∂μ) * (∫ x, x ∂lawA) +
          (∫ ω, (labeledCount label T false ω : ℝ) ∂μ) * (∫ x, x ∂lawB)) ∧
      (∫ x, x ∂lawA < -2 → ∫ x, x ∂lawB < 1 →
        (∀ᵐ ω ∂μ, labeledCount label T false ω ≤ labeledCount label T true ω) →
        0 < ∫ ω, (T ω : ℝ) ∂μ →
        ∫ ω, stoppedSum X T ω ∂μ < -(∫ ω, (T ω : ℝ) ∂μ) / 2) := by
  have hc : 0 ≤ c := by
    obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure μ
    exact (abs_nonneg _).trans (hb 0 ω)
  have h1 : ∫ ω, stoppedSum X T ω ∂μ =
      (∫ ω, (labeledCount label T true ω : ℝ) ∂μ) * (∫ x, x ∂lawA) +
        (∫ ω, (labeledCount label T false ω : ℝ) ∂μ) * (∫ x, x ∂lawB) := by
    rw [← part_law hX hl hT hb hi hA, ← part_law hX hl hT hb hi hB,
      ← integral_add (int_part hX hl hT hb hi true) (int_part hX hl hT hb hi false)]
    congr 1; ext ω
    exact split_sum (fun i => X i ω) (fun i => label i ω) (T ω)
  refine ⟨h1, fun mA mB hbal hpos => ?_⟩
  have hN : ∀ b, Integrable (fun ω => (labeledCount label T b ω : ℝ)) μ := by
    intro b
    have := int_part (μ := μ) (X := fun _ _ => (1 : ℝ)) (c := 1) (fun _ => measurable_const) hl hT
      (fun _ _ => by simp) hi b
    simpa [labeledCount] using this
  have hs : ∫ ω, (T ω : ℝ) ∂μ = ∫ ω, (labeledCount label T true ω : ℝ) ∂μ +
      ∫ ω, (labeledCount label T false ω : ℝ) ∂μ := by
    rw [← integral_add (hN true) (hN false)]
    congr 1; ext ω
    have := split_sum (fun _ => 1) (fun i => label i ω) (T ω)
    simpa [labeledCount] using this
  have hle : ∫ ω, (labeledCount label T false ω : ℝ) ∂μ ≤ ∫ ω, (labeledCount label T true ω : ℝ) ∂μ := by
    refine integral_mono_ae (hN false) (hN true) ?_
    filter_upwards [hbal] with ω h
    exact_mod_cast h
  have h0 : 0 ≤ ∫ ω, (labeledCount label T false ω : ℝ) ∂μ := integral_nonneg fun ω => Nat.cast_nonneg _
  rw [h1, hs]
  rw [hs] at hpos
  nlinarith

end OMA109384

namespace OMA109384
open MeasureTheory ProbabilityTheory OMA.S_mo_109384_c2

abbrev O := Bool × Bool × Bool × Bool × Bool

noncomputable def P : Measure O := (32 : ENNReal)⁻¹ • Measure.count

instance : IsProbabilityMeasure P := ⟨by
  rw [P, Measure.smul_apply, Measure.count_apply_finite _ Set.finite_univ]
  have : (Set.finite_univ (α := O)).toFinset.card = 32 := by
    rw [Set.Finite.toFinset_univ]; rfl
  rw [this, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma P_int (f : O → ℝ) : ∫ ω, f ω ∂P = (∑ ω, f ω) / 32 := by
  rw [P, integral_smul_measure, integral_count]
  simp [div_eq_inv_mul]

open Classical in
lemma P_set (p : O → Prop) :
    P {ω | p ω} = ENNReal.ofReal ((∑ ω, if p ω then (1 : ℝ) else 0) / 32) := by
  rw [← P_int, ← ofReal_measureReal (measure_ne_top P _)]
  congr 1
  rw [← integral_indicator_one (Set.toFinite _).measurableSet]
  congr 1

def val (g h : Bool) : ℝ := (if g then 12 else -18) + (if h then 1 else 0)

/-- The first variable has type `A`; the second one has type `A` or `B`, by the third coin; the others
are zeros of type `B`. The first one reveals whether the second one will be large. -/
def Xe : ℕ → O → ℝ
  | 0 => fun ω => val ω.1 (ω.2.2.1 && ω.2.1)
  | 1 => fun ω => if ω.2.2.1 then val ω.2.1 (ω.2.2.2.1 && ω.2.2.2.2) else 0
  | _ + 2 => fun _ => 0

def le : ℕ → O → Bool
  | 0 => fun _ => true
  | 1 => fun ω => ω.2.2.1
  | _ + 2 => fun _ => false
def Te : O → ℕ := fun ω => if (ω.2.2.1 && ω.2.1) then 2 else 1

lemma Xe_meas (i : ℕ) : Measurable (Xe i) := measurable_of_countable _

lemma mean_A' : ∫ x, x ∂(P.map (Xe 0)) = -11 / 4 := by
  rw [integral_map (Xe_meas 0).aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable,
    P_int]
  simp [Fintype.sum_prod_type, Xe, val]
  norm_num

lemma not_indep : ¬ IndepSet {ω | 2 ≤ Te ω} {ω | 0 < Xe 1 ω} P := by
  intro h
  have h1 := h.measure_inter_eq_mul
  have h2 : {ω : O | 2 ≤ Te ω} = {ω | (ω.2.2.1 && ω.2.1) = true} := by
    ext ω; simp only [Set.mem_ofPred_eq, Te]; split_ifs with h <;> simp [h]
  have h3 : {ω : O | 0 < Xe 1 ω} = {ω | (ω.2.2.1 && ω.2.1) = true} := by
    ext ⟨a, b, d, e, f⟩; simp only [Set.mem_ofPred_eq, Xe, val]
    cases b <;> cases d <;> cases e <;> cases f <;> norm_num
  rw [h2, h3, Set.inter_self] at h1
  have h4 : P {ω : O | (ω.2.2.1 && ω.2.1) = true} = ENNReal.ofReal (1 / 4) := by
    rw [P_set]; congr 1
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]; norm_num
  rw [h4] at h1
  have h5 := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h5
  norm_num at h5

lemma P_all {p : O → Prop} (h : ∀ ω, p ω) : P {ω | p ω} = 1 := by
  rw [show {ω | p ω} = Set.univ from Set.eq_univ_of_forall h]; exact measure_univ
lemma P_none {p : O → Prop} (h : ∀ ω, ¬ p ω) : P {ω | p ω} = 0 := by
  rw [show {ω | p ω} = ∅ from Set.eq_empty_of_forall_notMem h]; exact measure_empty

lemma second_A (s : Set ℝ) :
    P {ω | ω.2.2.1 = true ∧ Xe 1 ω ∈ s} = P {ω | ω.2.2.1 = true} * P {ω | Xe 0 ω ∈ s} := by
  classical
  rw [P_set, P_set, P_set, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Xe, val, Bool.and_true, Bool.and_false,
    Bool.true_and, Bool.false_and, if_true, if_false, true_and, false_and, Bool.false_eq_true]
  split_ifs <;> norm_num

lemma second_B (s : Set ℝ) (hs : MeasurableSet s) :
    P {ω | ω.2.2.1 = false ∧ Xe 1 ω ∈ s} = P {ω | ω.2.2.1 = false} * Measure.dirac 0 s := by
  rw [Measure.dirac_apply' _ hs]
  by_cases h : (0 : ℝ) ∈ s
  · simp only [Set.indicator_of_mem h, Pi.one_apply, mul_one]
    congr 1; ext ⟨a, b, d, e, f⟩
    cases d <;> simp [Xe, h]
  · simp only [Set.indicator_of_notMem h, mul_zero]
    refine P_none ?_
    rintro ⟨a, b, d, e, f⟩ ⟨h1, h2⟩
    obtain rfl : d = false := h1
    exact h (by simpa [Xe] using h2)

lemma cntB (ω : O) : labeledCount le Te false ω = 0 := by
  obtain ⟨a, b, d, e, f⟩ := ω
  cases b <;> cases d <;> rfl

lemma setting : Setting P Xe le Te (P.map (Xe 0)) (Measure.dirac 0) 18 where
  measurable_X := Xe_meas
  measurable_label i := measurable_of_countable _
  bounded i ω := by
    obtain ⟨a, b, d, e, f⟩ := ω
    match i with
    | 0 => cases a <;> cases b <;> cases d <;> norm_num [Xe, val, abs_le]
    | 1 => cases b <;> cases d <;> cases e <;> cases f <;> norm_num [Xe, val, abs_le]
    | i + 2 => norm_num [Xe]
  dependent h := by
    have h1 := h.indepFun (show (0 : ℕ) ≠ 1 by norm_num)
    have h2 := h1.measure_inter_preimage_eq_mul {13, -17} {13, 12} (by measurability) (by measurability)
    apply not_indep
    have h3 : {ω : O | 2 ≤ Te ω} = Xe 0 ⁻¹' {13, -17} := by
      ext ⟨a, b, d, e, f⟩
      simp only [Set.mem_ofPred_eq, Te, Xe, val, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      cases a <;> cases b <;> cases d <;> norm_num
    have h4 : {ω : O | 0 < Xe 1 ω} = Xe 1 ⁻¹' {13, 12} := by
      ext ⟨a, b, d, e, f⟩
      simp only [Set.mem_ofPred_eq, Xe, val, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
      cases b <;> cases d <;> cases e <;> cases f <;> norm_num
    rw [h3, h4]
    exact (indepSet_iff_measure_inter_eq_mul (Xe_meas 0 (by measurability))
      (Xe_meas 1 (by measurability)) P).2 h2
  different_marginals := by
    refine ⟨0, 2, fun h => ?_⟩
    have h1 := congrArg (fun ν : Measure ℝ => ∫ x, x ∂ν) h
    simp only [mean_A'] at h1
    rw [integral_map (Xe_meas 2).aemeasurable (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable,
      P_int] at h1
    simp [Xe] at h1
  stopping := by
    intro i
    suffices h : MeasurableSet[past Xe Xe_meas i] {ω : O | Te ω ≤ i} by
      have e : {ω : O | Te ω ≤ i} = {ω | (fun ω => (Te ω : WithTop ℕ)) ω ≤ (i : WithTop ℕ)} := by
        ext ω; exact (Nat.cast_le (α := WithTop ℕ)).symm
      exact e ▸ h
    match i with
    | 0 =>
      have : {ω : O | Te ω ≤ 0} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω (h : Te ω ≤ 0) => ?_
        unfold Te at h; split_ifs at h <;> omega
      rw [this]; exact @MeasurableSet.empty _ (past Xe Xe_meas 0)
    | 1 =>
      have : {ω : O | Te ω ≤ 1} = Xe 0 ⁻¹' {12, -18} := by
        ext ⟨a, b, d, e, f⟩
        show Te (a, b, d, e, f) ≤ 1 ↔ val a (d && b) = 12 ∨ val a (d && b) = -18
        cases a <;> cases b <;> cases d <;> norm_num [Te, val]
      rw [this]
      have hle : Measurable[past Xe Xe_meas 1] (Xe 0) :=
        (Filtration.stronglyAdapted_natural (u := observed Xe) _ 1).measurable
      exact hle (show MeasurableSet ({12, -18} : Set ℝ) by measurability)
    | i + 2 =>
      have : {ω : O | Te ω ≤ i + 2} = Set.univ := by
        refine Set.eq_univ_of_forall fun ω => ?_
        show Te ω ≤ i + 2
        unfold Te; split_ifs <;> omega
      rw [this]; exact @MeasurableSet.univ _ (past Xe Xe_meas (i + 2))
  integrable_T := Integrable.of_finite
  future := by
    intro j s hs
    match j with
    | 0 =>
      have : {ω : O | 0 ≤ Te ω} = Set.univ := by ext; simp
      rw [this, Set.univ_inter, measure_univ, one_mul]
    | 1 =>
      have : {ω : O | 1 ≤ Te ω} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Te]; split_ifs <;> norm_num
      rw [this, Set.univ_inter, measure_univ, one_mul]
    | j + 2 =>
      have h1 : (fun (ω : O) k => Xe (j + 2 + k) ω) = fun _ _ => 0 := by
        ext ω k
        rw [show j + 2 + k = (j + k) + 2 by ring]; rfl
      rw [h1]
      by_cases h : (fun _ : ℕ => (0 : ℝ)) ∈ s
      · rw [Set.preimage_const_of_mem h, Set.inter_univ, measure_univ, mul_one]
      · rw [Set.preimage_const_of_notMem h, Set.inter_empty, measure_empty, mul_zero]
  different_laws h := by
    have h1 := congrArg (fun ν : Measure ℝ => ∫ x, x ∂ν) h
    simp only [mean_A', integral_dirac] at h1
    norm_num at h1
  law_A := by
    intro i s hs
    match i with
    | 0 =>
      rw [P_all (p := fun ω => le 0 ω = true) (fun ω => rfl), one_mul, Measure.map_apply (Xe_meas 0) hs]
      congr 1; ext ω; simp [le]
    | 1 =>
      rw [Measure.map_apply (Xe_meas 0) hs]
      exact second_A s
    | i + 2 =>
      rw [P_none (fun ω => by simp [le]), P_none (fun ω => by simp [le]), zero_mul]
  law_B := by
    intro i s hs
    match i with
    | 0 => rw [P_none (fun ω => by simp [le]), P_none (fun ω => by simp [le]), zero_mul]
    | 1 => exact second_B s hs
    | i + 2 =>
      rw [P_all (p := fun ω => le (i + 2) ω = false) (fun ω => by simp [le]), one_mul,
        Measure.dirac_apply' _ hs]
      by_cases h : (0 : ℝ) ∈ s
      · rw [P_all (fun ω => ⟨by simp [le], h⟩)]; simp [h]
      · rw [P_none (fun ω hc => h hc.2)]; simp [h]
  mean_A := by rw [mean_A']; norm_num
  mean_B := by simp
  balance ω := by rw [cntB]; exact Nat.zero_le _

lemma cntA (ω : O) : labeledCount le Te true ω = Te ω := by
  obtain ⟨a, b, d, e, f⟩ := ω
  cases b <;> cases d <;> rfl

lemma both : 0 < P {ω | le 1 ω = true} ∧ 0 < P {ω | le 1 ω = false} := by
  constructor
  · rw [P_set, ENNReal.ofReal_pos]; simp [Fintype.sum_prod_type, le]
  · rw [P_set, ENNReal.ofReal_pos]; simp [Fintype.sum_prod_type, le]

lemma realized (i : ℕ) :
    ∃ g : (ℕ → ℝ) → Bool, Measurable g ∧ ∀ ω, le i ω = g (fun k => Xe k ω) := by
  match i with
  | 0 => exact ⟨fun _ => true, measurable_const, fun _ => rfl⟩
  | 1 =>
    classical
    refine ⟨fun x => if x 1 = 0 then false else true, ?_, ?_⟩
    · exact Measurable.ite (measurable_pi_apply 1 (measurableSet_singleton 0)) measurable_const
        measurable_const
    · rintro ⟨a, b, d, e, f⟩
      cases b <;> cases d <;> cases e <;> cases f <;> norm_num [le, Xe, val]
  | i + 2 => exact ⟨fun _ => false, measurable_const, fun _ => rfl⟩

lemma ET : ∫ ω, (Te ω : ℝ) ∂P = 5 / 4 := by
  rw [P_int]; simp [Fintype.sum_prod_type, Te]; norm_num

lemma ES : ∫ ω, stoppedSum Xe Te ω ∂P = 5 / 16 := by
  rw [P_int]
  simp [Fintype.sum_prod_type, stoppedSum, Te, Finset.sum_range_succ, Xe, val]; norm_num

end OMA109384


open MeasureTheory OMA109384 OMA.S_mo_109384_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_109384_c2.main := by
  refine ⟨⟨O, inferInstance, P, inferInstance, Xe, le, Te, P.map (Xe 0), Measure.dirac 0,
    Measure.isProbabilityMeasure_map (Xe_meas 0).aemeasurable, inferInstance, 18, setting, ?_, ?_, ?_,
    ?_, ⟨1, both⟩, realized, not_indep⟩,
    fun μ _ X label T lawA lawB c h1 h2 h3 h4 h5 h6 h7 =>
      positive μ X label T lawA lawB c h1 h2 h3 h4 h5 h6 h7⟩
  · intro ω; unfold Te; split_ifs <;> norm_num
  · rw [ES]; norm_num
  · rw [ET]; norm_num
  · simp_rw [cntA, cntB]
    rw [ET, mean_A', integral_dirac]; norm_num
