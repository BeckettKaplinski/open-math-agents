import OMAStatements.S_mo_79854_c2
open MeasureTheory ProbabilityTheory Filter Finset OMA.S_mo_79854_c2
open scoped Topology

namespace RandomDistances

variable {X : Type} [MetricSpace X] {n : ℕ}

private lemma splitSum (p : ℕ) (f : (Fin (p+1) → Fin n) → ℝ) :
    ∑ x, f x = ∑ i, ∑ t : Fin p → Fin n, f (Fin.cons i t) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (p+1) => Fin n)) f,
    Fintype.sum_prod_type]
  rfl

omit [MetricSpace X] in
private lemma tailMap {p : ℕ} (x : Fin n → X) (i : Fin n) (t : Fin p → Fin n) :
    Fin.tail (x ∘ (Fin.cons i t : Fin (p+1) → Fin n)) = x ∘ t := by
  funext j
  simp [Fin.tail]

private lemma entries (x : Fin n → X) (p : ℕ) (i j : Fin n) :
    (distances x ^ (p+1)) i j =
      ∑ t : Fin p → Fin n, path p (x i) (x ∘ t) (x j) := by
  induction p generalizing i with
  | zero => simp [path, distances]
  | succ p ih =>
    rw [pow_succ', Matrix.mul_apply, splitSum]
    refine sum_congr rfl fun k _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp [path, tailMap, Function.comp_apply, distances]

private lemma expansion (x : Fin n → X) (p : ℕ) :
    (((n : ℝ)⁻¹ • distances x) ^ (p+1)).trace =
      ((n : ℝ) ^ (p+1))⁻¹ * ∑ t : Fin (p+1) → Fin n, cycle p (x ∘ t) := by
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul, inv_pow, splitSum, Matrix.trace]
  simp [Matrix.diag_apply, entries, cycle, tailMap, Function.comp_apply]


private lemma separated : ¬ Nonempty (ℝ ≃ₜ Punctured) := by
  rintro ⟨e⟩
  let a : Punctured := ⟨-1, by norm_num⟩
  let b : Punctured := ⟨1, by norm_num⟩
  have h := isPreconnected_univ.intermediate_value (Set.mem_univ (e.symm a))
    (Set.mem_univ (e.symm b)) (continuous_subtype_val.comp e.continuous).continuousOn
  obtain ⟨x, _, hx⟩ := h (show (0 : ℝ) ∈ _ by simp [a, b])
  exact (e x).property hx

private lemma sameLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    [Measure.IsOpenPosMeasure μ] :
    ∃ ν : Measure Punctured, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧
      Measure.IsOpenPosMeasure ν ∧ ∀ k : ℕ,
        (iid μ k).map (fun x i j => distances x i j) =
        (iid ν k).map (fun x i j => distances x i j) := by
  let f : Punctured → ℝ := Subtype.val
  have ho : IsOpen {x : ℝ | x ≠ 0} := isClosed_singleton.isOpen_compl
  have he : MeasurableEmbedding f := MeasurableEmbedding.subtype_coe ho.measurableSet
  let ν := μ.comap f
  have hp : MeasurePreserving f ν μ := by
    refine ⟨he.measurable, (he.map_comap μ).trans (Measure.restrict_eq_self_of_ae_mem ?_)⟩
    have hne : ∀ᵐ x ∂μ, x ≠ (0 : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  have hprob : IsProbabilityMeasure ν := by
    constructor
    change ν (f ⁻¹' Set.univ) = 1
    rw [← Measure.map_apply he.measurable MeasurableSet.univ, hp.map_eq, measure_univ]
  refine ⟨ν, hprob, ⟨fun x => ?_⟩, ⟨fun U hU hne => ?_⟩, fun k => ?_⟩
  · rw [he.comap_apply, Set.image_singleton, measure_singleton]
  · rw [he.comap_apply]
    exact ((ho.isOpenMap_subtype_val) U hU).measure_ne_zero μ (hne.image f)
  · have h : MeasurePreserving (fun x i => f (x i)) (iid ν k) (iid μ k) :=
      measurePreserving_pi (fun _ => ν) (fun _ => μ) (fun _ => hp)
    rw [← h.map_eq, Measure.map_map _ h.measurable]
    · rfl
    · unfold distances
      fun_prop

variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
private lemma select {k : ℕ} (t : Fin k → Fin n) (ht : Function.Injective t) :
    (iid μ n).map (fun x => x ∘ t) = iid μ k := by
  have hi : iIndepFun (fun (i : Fin n) (x : Fin n → X) => x i) (iid μ n) :=
    iIndepFun_pi (μ := fun _ => μ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (t i)).aemeasurable)).mp (hi.precomp ht)
  refine h.trans ?_
  exact congrArg Measure.pi (funext fun i =>
    (measurePreserving_eval (fun _ : Fin n => μ) (t i)).map_eq)


section
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

private lemma pathCont (p : ℕ) {Z : Type} [TopologicalSpace Z]
    {a b : Z → X} {x : Z → Fin p → X} (ha : Continuous a)
    (hx : Continuous x) (hb : Continuous b) :
    Continuous (fun z => path p (a z) (x z) (b z)) := by
  induction p generalizing a with
  | zero => simpa [path] using ha.dist hb
  | succ p ih =>
    simp only [path]
    have h0 := (continuous_apply 0).comp hx
    exact (ha.dist h0).mul (ih (x := fun z => Fin.tail (x z)) h0
      (continuous_pi fun i => (continuous_apply i.succ).comp hx))

private lemma cycleCont (p : ℕ) : Continuous (cycle (X := X) p) :=
  pathCont (X := X) (Z := Fin (p+1) → X) p (a := fun x => x 0)
    (b := fun x => x 0) (x := fun x => Fin.tail x) (continuous_apply 0)
    (continuous_pi fun i => continuous_apply i.succ) (continuous_apply 0)

private lemma bound {D : ℝ} (diam : ∀ a b : X, dist a b ≤ D)
    (p : ℕ) (a : X) (x : Fin p → X) (b : X) :
    ‖path p a x b‖ ≤ D ^ (p+1) := by
  induction p generalizing a with
  | zero => simpa [path, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using diam a b
  | succ p ih =>
    rw [path, norm_mul, pow_succ' D (p+1)]
    exact mul_le_mul (by simpa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using diam a (x 0))
      (ih _ _) (norm_nonneg _) (dist_nonneg.trans (diam a b))


end

/-- 含重复下标的元组占比趋于零。 -/
private lemma average (k : ℕ) (F : ∀ n : ℕ, (Fin k → Fin n) → ℝ) (c B : ℝ)
    (hF : ∀ n t, ‖F n t‖ ≤ B) (hc : ∀ n t, Function.Injective t → F n t = c) :
    Tendsto (fun n : ℕ => ((n : ℝ)^k)⁻¹ * ∑ t, F n t) atTop (𝓝 c) := by
  classical
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ)^k ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have hr : Tendsto (fun n : ℕ => (n.descFactorial k : ℝ) / (n : ℝ)^k)
      atTop (𝓝 1) := (Asymptotics.isEquivalent_iff_tendsto_one hz).mp
        (isEquivalent_descFactorial k)
  have hl := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub hr).mul_const (B + ‖c‖)
  rw [sub_self, zero_mul] at hl
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [hz] with n hn
  let I := fun t : Fin k → Fin n => Function.Injective t
  have hcard : (univ.filter I).card = n.descFactorial k := by
    let e : {t // I t} ≃ (Fin k ↪ Fin n) :=
      ⟨fun t => ⟨t.val, t.property⟩, fun t => ⟨t.toFun, t.injective⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin]
  have hconst (a : ℝ) : (∑ _t : Fin k → Fin n, a) = (n : ℝ)^k * a := by
    simp
  change ‖((n : ℝ)^k)⁻¹ * ∑ t, F n t - c‖ ≤
    (1 - (n.descFactorial k : ℝ) / (n : ℝ)^k) * (B + ‖c‖)
  rw [show ((n : ℝ)^k)⁻¹ * ∑ t, F n t - c =
      ((n : ℝ)^k)⁻¹ * ∑ t, (F n t - c) by
        rw [sum_sub_distrib, hconst, mul_sub, inv_mul_cancel_left₀ hn],
      norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ ((n : ℝ)^k)⁻¹)]
  let C := B + ‖c‖
  calc
    _ ≤ ((n : ℝ)^k)⁻¹ * ∑ t, (C - if I t then C else 0) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
      by_cases ht : I t
      · simp [ht, hc n t ht]
      · rw [if_neg ht, sub_zero]
        exact (norm_sub_le _ _).trans (add_le_add_left (hF n t) _)
    _ = _ := by
      rw [sum_sub_distrib, hconst, ← sum_filter, sum_const, hcard, nsmul_eq_mul]
      dsimp [C]
      field_simp


private lemma moments (D : ℝ) (diam : ∀ a b : X, dist a b ≤ D) (p : ℕ) :
    Tendsto (fun n : ℕ => ∫ x, (((n : ℝ)⁻¹ • distances x) ^ (p+1)).trace ∂iid μ n)
      atTop (𝓝 (∫ x, cycle p x ∂iid μ (p+1))) := by
  let F := fun (n : ℕ) (t : Fin (p+1) → Fin n) => ∫ x, cycle p (x ∘ t) ∂iid μ n
  have hb (n : ℕ) (t : Fin (p+1) → Fin n) :
      ∀ᵐ x ∂iid μ n, ‖cycle p (x ∘ t)‖ ≤ D ^ (p+1) :=
    Eventually.of_forall fun x => bound diam p _ _ _
  have hm (n : ℕ) (t : Fin (p+1) → Fin n) :
      Measurable (fun x : Fin n → X => x ∘ t) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (t i)
  have hF (n : ℕ) (t : Fin (p+1) → Fin n) : ‖F n t‖ ≤ D^(p+1) := by
    simpa [F] using norm_integral_le_of_norm_le_const (hb n t)
  have hc (n : ℕ) (t : Fin (p+1) → Fin n) (ht : Function.Injective t) :
      F n t = ∫ x, cycle p x ∂iid μ (p+1) := by
    rw [← select μ t ht, integral_map (hm n t).aemeasurable
      (cycleCont p).aestronglyMeasurable]
  apply (average _ F _ _ hF hc).congr
  intro n
  simp_rw [expansion]
  rw [integral_const_mul, integral_finsetSum]
  · intro t _
    exact Integrable.mono' (integrable_const (D^(p+1)))
      ((cycleCont p).measurable.comp (hm n t)).aestronglyMeasurable (hb n t)

end RandomDistances

open RandomDistances in
theorem OMA.solution : type_of% @OMA.S_mo_79854_c2.main := by
  refine ⟨separated, sameLaw, ?_⟩
  intro Y _ _ _ _ μ _ D _ diam p
  exact moments μ D diam p

