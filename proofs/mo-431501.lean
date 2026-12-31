import OMAStatements.S_mo_431501

-- Test u with u - v^2/u and v with v - u^2/v; one symmetric lemma S gives integrability, the weak identity and the gradient.
open OMA.S_mo_431501 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_431501.main := by
  intro N Ω o hb d hd r K hr hK ⟨M, hM⟩ _ s k hs hk hrs hKk u v hu hv hU hV
  have I (q c : (Fin N → ℝ) → ℝ) M (hq : Measurable q) (hM : ∀ x, |q x| ≤ M) (hc : Continuous c) : IntegrableOn (fun x => q x * c x) Ω :=
    ((hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure).bdd_mul (c := M) hq.aestronglyMeasurable (.of_forall hM)
  let g (u v : (Fin N → ℝ) → ℝ) y := u y - v y ^ 2 * (u y)⁻¹
  let F u v x := d * ∑ i, fderiv ℝ u x (Pi.single i 1) * fderiv ℝ (g u v) x (Pi.single i 1)
  let R u v x := r x * u x * (1 - u x / K x) * g u v x
  have k0 x := hk.trans (hKk x)
  have r0 x := hs.trans (hrs x)
  have S u v (hu : ∀ x, 0 < u x) (hU : IsWeakSol Ω d r K u) (hV : ContDiff ℝ 1 v) : IntegrableOn (F u v) Ω ∧ IntegrableOn (R u v) Ω ∧ ∫ x in Ω, F u v x = ∫ x in Ω, R u v x ∧ ∀ x w, fderiv ℝ (g u v) x w = fderiv ℝ u x w * (1 + (v x / u x) ^ 2) - 2 * (v x / u x) * fderiv ℝ v x w := by
    have ⟨a, b⟩ := hU
    have G : ContDiff ℝ 1 (g u v) := a.sub ((hV.pow 2).mul (a.inv fun x => (hu x).ne'))
    have := a.continuous
    have := G.continuous
    have := a.continuous_fderiv one_ne_zero
    have := G.continuous_fderiv one_ne_zero
    refine ⟨I _ _ |d| measurable_const (by simp) (by fun_prop), ?_, b _ G, fun x w => ?_⟩
    · refine ((I _ (fun x => u x * g u v x) M hr hM (by fun_prop)).sub (I _ (fun x => u x ^ 2 * g u v x) (M / k) (hr.div hK) (fun x => ?_) (by fun_prop))).congr (.of_forall fun x => ?_)
      · rw [Pi.div_apply, abs_div, abs_of_pos (k0 x)]
        have := hM x
        have := (abs_nonneg _).trans this
        gcongr
        exact (hKk x).le
      · simp [R]
        ring
    · have p := (a.differentiable one_ne_zero x).hasFDerivAt
      have q := (hV.differentiable one_ne_zero x).hasFDerivAt
      have := (hu x).ne'
      rw [HasFDerivAt.fderiv (f := g u v) (p.sub ((q.pow 2).mul ((hasDerivAt_inv this).comp_hasFDerivAt x p)))]
      simp
      field_simp
      ring
  have ⟨a, b, c, e⟩ := S u v hu hU hV.1
  have ⟨a', b', c', e'⟩ := S v u hv hV hU.1
  have A : 0 ≤ ∫ x in Ω, (F u v x + F v u x) := integral_nonneg fun x => by
    simp only [F, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_nonneg hd.le (Finset.sum_nonneg fun i _ => ?_)
    rw [e, e']
    have := hu x
    have := hv x
    refine (by positivity : 0 ≤ (fderiv ℝ u x (Pi.single i 1) - u x / v x * fderiv ℝ v x (Pi.single i 1)) ^ 2 + (fderiv ℝ v x (Pi.single i 1) - v x / u x * fderiv ℝ u x (Pi.single i 1)) ^ 2).trans_eq ?_
    field_simp
    ring
  rw [integral_add a a', c, c', ← integral_add b b'] at A
  have E x : -(R u v x + R v u x) = r x / K x * (u x + v x) * (u x - v x) ^ 2 := by
    have := (hu x).ne'
    have := (hv x).ne'
    have := (k0 x).ne'
    simp only [R, g]
    field_simp
    ring
  have P x : 0 < r x / K x * (u x + v x) := mul_pos (div_pos (r0 x) (k0 x)) (add_pos (hu x) (hv x))
  have H : 0 ≤ fun x => -(R u v x + R v u x) := fun x =>
    (mul_nonneg (P x).le (sq_nonneg _)).trans_eq (E x).symm
  have z := (integral_eq_zero_iff_of_nonneg H (b.add b').neg).1 (by
    refine le_antisymm ?_ (integral_nonneg H)
    rw [integral_neg]
    linarith)
  refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ o hU.1.continuous.continuousOn hV.1.continuous.continuousOn
  filter_upwards [z] with x h
  rw [E] at h
  simpa [(P x).ne', sub_eq_zero] using h
