import OMAStatements.S_mo_81250_c2

open MeasureTheory OMA.S_mo_81250_c2

private theorem clip_min {g : ℝ → ℝ} {r t : ℝ} (hd : Differentiable ℝ g)
    (hm : Monotone (deriv g)) (hz : deriv g r = 0) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g (min 1 (max 0 r)) ≤ g t := by
  rcases le_total r t with h | h
  · have inc : MonotoneOn g (Set.Ici r) :=
      monotoneOn_of_deriv_nonneg (convex_Ici r) hd.continuous.continuousOn
        hd.differentiableOn (fun x hx => hz ▸ hm (show x ∈ Set.Ici r from interior_subset hx))
    exact inc (le_min (h.trans ht.2) (le_max_right _ _)) h
      (min_le_of_right_le (max_le ht.1 h))
  · have dec : AntitoneOn g (Set.Iic r) :=
      antitoneOn_of_deriv_nonpos (convex_Iic r) hd.continuous.continuousOn
        hd.differentiableOn (fun x hx => (hm (show x ∈ Set.Iic r from interior_subset hx)).trans_eq hz)
    exact dec h (min_le_of_right_le (max_le (ht.1.trans h) le_rfl))
      (le_min ht.2 (h.trans (le_max_right _ _)))

private theorem integrate_density {n : ℕ} {F : Fin n → ℝ → ℝ → ℝ} (p : Fin n → ℝ)
    {f : ℝ → ℝ} (hf : ∀ i, Integrable (fun x => F i x (f x))) :
    Integrable (fun x => density F p x (f x)) ∧
    (∫ x, density F p x (f x)) = ∑ i, p i * moments F f i := by
  have hi : ∀ i ∈ Finset.univ, Integrable (fun x => p i * F i x (f x)) :=
    fun i _ => (hf i).const_mul (p i)
  unfold density moments
  exact ⟨integrable_finsetSum _ hi, (integral_finsetSum _ hi).trans
    (Finset.sum_congr rfl fun i _ => integral_const_mul _ _)⟩

theorem OMA.solution : type_of% @OMA.S_mo_81250_c2.main := by
  intro n F H p r hint hr hroot u hs
  have hu : feasible u :=
    ⟨measurable_const.min (measurable_const.max hr),
      fun x => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩⟩
  refine ⟨hu, ?_⟩
  intro f hf
  obtain ⟨iu, eu⟩ := integrate_density p (hint u hu)
  obtain ⟨ifn, ef⟩ := integrate_density p (hint f hf)
  have h := integral_mono_ae iu ifn (by
    filter_upwards [hroot] with x hx
    exact clip_min hx.1 hx.2.1 hx.2.2 (hf.2 x))
  rw [eu, ef] at h
  apply le_trans _ (hs (moments F f))
  simp only [mul_sub, Finset.sum_sub_distrib]
  exact le_add_of_nonneg_right (sub_nonneg.mpr h)
