import OMAStatements.S_mo_461835_c2

open OMA.S_mo_461835_c2 Set Metric Filter Topology

private lemma root_bound (x y d : ℝ) (hd : 0 ≤ d) (h : x - y ≤ d) :
    √x - √y ≤ √d := by
  apply sub_le_iff_le_add.mpr
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hy : y ≤ (√y)^2 := by
    rcases le_total 0 y with h' | h'
    · exact (Real.sq_sqrt h').ge
    · exact h'.trans (sq_nonneg _)
  nlinarith [Real.sq_sqrt hd, mul_nonneg (Real.sqrt_nonneg d) (Real.sqrt_nonneg y)]

private lemma field_regular :
    Regular 0 (1/2) (fun p : ℝ × ℝ => √p.2) univ := by
  refine ⟨(by simpa only [Nat.cast_zero, contDiffOn_zero] using
    (continuous_snd.sqrt.continuousOn : ContinuousOn (fun p : ℝ × ℝ => √p.2) univ)), ?_⟩
  intro p _
  refine ⟨1, 1, one_pos, zero_le_one, subset_univ _, ?_⟩
  intro x _ y _
  refine ⟨?_, fun j hj hj' => by omega⟩
  rw [one_mul, ← Real.sqrt_eq_rpow, Real.dist_eq, abs_le]
  have h : |x.2 - y.2| ≤ dist x y := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  constructor
  · linarith [root_bound y.2 x.2 (dist x y) dist_nonneg (by linarith [(abs_le.mp h).1])]
  · exact root_bound _ _ _ dist_nonneg (abs_le.mp h).2

private lemma separate (f : ℝ → ℝ) (t : ℝ) (ht : 0 < t)
    (hf : ∀ s ∈ Icc 0 t, HasDerivAt f (√(f s)) s) :
    (f 0 < 0 → f t ≤ 0) ∧ (0 < f 0 → t / 2 ≤ √(f t)) := by
  have hc : ContinuousOn f (Icc 0 t) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  have hm : MonotoneOn f (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s => √(f s)) (convex_Icc _ _) hc
      (fun s hs => (hf s (interior_subset hs)).hasDerivWithinAt) (fun _ _ => Real.sqrt_nonneg _)
  constructor
  · intro h
    by_contra! hpos
    obtain ⟨b, hb, he⟩ := intermediate_value_Icc ht.le hc
      (show f 0 / 2 ∈ Icc (f 0) (f t) from ⟨by linarith, by linarith⟩)
    have hb0 : 0 < b := lt_of_le_of_ne hb.1 (by intro e; rw [← e] at he; linarith)
    have sub : Icc 0 b ⊆ Icc 0 t := Icc_subset_Icc_right hb.2
    obtain ⟨c, hcc, eq⟩ := exists_hasDerivAt_eq_slope f (fun s => √(f s)) hb0
      (hc.mono sub) (fun s hs => hf s (sub (Ioo_subset_Icc_self hs)))
    have hcb := hm (sub (Ioo_subset_Icc_self hcc)) hb hcc.2.le
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith : f c ≤ 0)] at eq
    linarith [(eq_div_iff (by linarith : b - 0 ≠ 0)).mp eq]
  · intro h
    have hd : ∀ s ∈ Ioo 0 t, HasDerivAt (fun u => √(f u)) (1 / 2) s := by
      intro s hs
      have hp := h.trans_le (hm (left_mem_Icc.mpr ht.le) (Ioo_subset_Icc_self hs) hs.1.le)
      have he := (hf s (Ioo_subset_Icc_self hs)).sqrt hp.ne'
      rwa [show √(f s) / (2 * √(f s)) = 1 / 2 by
        have := (Real.sqrt_pos.2 hp).ne'
        field_simp] at he
    obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 1 / 2) ht hc.sqrt hd
    linarith [(eq_div_iff (by linarith : t - 0 ≠ 0)).mp he, Real.sqrt_nonneg (f 0)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461835_c2.main) := by
  intro H
  obtain ⟨r, φ, hr, hreg, hsol⟩ := H 0 (1/2) (by norm_num) (by norm_num)
    ℝ _ univ isOpen_univ field_regular 0 (mem_univ _)
  let t := r / 2
  have ht : 0 < t := by unfold t; linarith
  have htr : t < r := by unfold t; linarith
  have hm : (t, (0 : ℝ)) ∈ ball ((0 : ℝ), (0 : ℝ)) r := by
    simp [mem_ball, Prod.dist_eq, abs_of_pos ht, htr, hr]
  have hc : ContinuousAt (fun x : ℝ => φ (t, x)) 0 :=
    (hreg.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hm)).comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have hs (x : ℝ) (hx : x ∈ ball (0 : ℝ) r) :
      (x < 0 → φ (t, x) ≤ 0) ∧ (0 < x → t/2 ≤ √(φ (t, x))) := by
    obtain ⟨hi, hd⟩ := hsol x hx
    simpa only [hi] using separate (fun s => φ (s, x)) t ht
      (fun s h => (hd s ⟨by linarith [h.1], h.2.trans_lt htr⟩).2)
  have hn : φ (t, 0) ≤ 0 := by
    apply le_of_tendsto (hc.continuousWithinAt (s := Iio 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)]
      with x hx hb using (hs x hb).1 hx
  have hp : t/2 ≤ √(φ (t, 0)) := by
    apply ge_of_tendsto (hc.sqrt.continuousWithinAt (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr)]
      with x hx hb using (hs x hb).2 hx
  rw [Real.sqrt_eq_zero_of_nonpos hn] at hp
  linarith
