import OMAStatements.S_mo_342160_c2

open OMA.S_mo_342160_c2 MeasureTheory Filter
open scoped ENNReal Topology

namespace Perturbation

variable {n : ℕ}

private def cell (m : ℕ) (k : Fin n → ℤ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun i => Set.Ico (lo m k i) (hi m k i))

private noncomputable def indexOf (z : Fin n → ℝ) (m : ℕ) (i : Fin n) : ℤ :=
  ⌊z i * ((m : ℝ) + 1)⌋

private lemma mem_cell {z : Fin n → ℝ} {m : ℕ} {k : Fin n → ℤ} :
    z ∈ cell m k ↔ indexOf z m = k := by
  have h : 0 < (m : ℝ) + 1 := by positivity
  simp only [cell, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_Ico, lo, hi,
    div_le_iff₀ h, lt_div_iff₀ h, funext_iff, indexOf, Int.floor_eq_iff]

private lemma measurable_cell (m : ℕ) (k : Fin n → ℤ) : MeasurableSet (cell m k) :=
  MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Ico)

private lemma eventually_in_grid (z : Fin n → ℝ) :
    ∀ᶠ m in atTop, indexOf z m ∈ grid n m := by
  simp only [grid, Fintype.mem_piFinset, Finset.mem_Icc]
  refine eventually_all.mpr fun i => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt |z i|
  filter_upwards [eventually_ge_atTop N] with m hm
  have h : |z i| ≤ (m : ℝ) + 1 := by
    have : (N : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hp : 0 ≤ (m : ℝ) + 1 := by positivity
  have hl := mul_le_mul_of_nonneg_right (abs_le.mp h).1 hp
  have hu := mul_le_mul_of_nonneg_right (abs_le.mp h).2 hp
  constructor
  · apply Int.le_floor.mpr
    push_cast
    nlinarith
  · have hu' : (indexOf z m i : ℝ) ≤ ((m : ℝ) + 1)^2 := by
      exact (Int.floor_le _).trans (by nlinarith)
    exact_mod_cast hu'

private lemma corner_limits (z : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun m => lo m (indexOf z m) i) atTop (𝓝 (z i)) ∧
    Tendsto (fun m => hi m (indexOf z m) i) atTop (𝓝 (z i)) := by
  have hz (m : ℕ) : z i ∈ Set.Ico (lo m (indexOf z m) i) (hi m (indexOf z m) i) :=
    Set.mem_univ_pi.mp (show z ∈ cell m (indexOf z m) from mem_cell.mpr rfl) i
  have hd (m : ℕ) : hi m (indexOf z m) i =
      lo m (indexOf z m) i + 1 / ((m : ℝ) + 1) := by
    simp only [hi, lo, add_div]
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc : Tendsto (fun _ : ℕ => z i) atTop (𝓝 (z i)) := tendsto_const_nhds
  have hl : Tendsto (fun m => lo m (indexOf z m) i) atTop (𝓝 (z i)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun m : ℕ => z i - 1 / ((m : ℝ) + 1)) atTop (𝓝 (z i)) by
        simpa using hc.sub ht) hc ?_ (fun m => (hz m).1)
    intro m
    exact sub_le_iff_le_add.mpr ((hz m).2.le.trans_eq (hd m))
  refine ⟨hl, ?_⟩
  simp_rw [hd]
  simpa using hl.add ht

private lemma swing_limit {x y : Fin n → ℝ} {a b : ℕ → Fin n → ℝ}
    (ha : ∀ i, Tendsto (fun m => a m i) atTop (𝓝 (x i)))
    (hb : ∀ i, Tendsto (fun m => b m i) atTop (𝓝 (y i))) (s t : Finset (Fin n)) :
    Tendsto (fun m => swing s t (a m) (b m)) atTop (𝓝 (swing s t x y)) := by
  unfold swing cost
  exact (tendsto_finsetSum _ (fun i _ => ha i)).sub (tendsto_finsetSum _ (fun i _ => hb i))

private def covered (test : (Fin n → ℝ) → (Fin n → ℝ) → Prop) (m : ℕ) : Set (Fin n → ℝ) := by
  classical
  exact ⋃ k ∈ (grid n m).filter (fun k => test (lo m k) (hi m k)), cell m k

private lemma measurable_covered (test : (Fin n → ℝ) → (Fin n → ℝ) → Prop) (m : ℕ) :
    MeasurableSet (covered test m) := by
  unfold covered
  exact MeasurableSet.biUnion (Finset.countable_toSet _) (fun k _ => measurable_cell m k)

private lemma mem_covered {test : (Fin n → ℝ) → (Fin n → ℝ) → Prop} {m : ℕ} {z : Fin n → ℝ} :
    z ∈ covered test m ↔ indexOf z m ∈ grid n m ∧
      test (lo m (indexOf z m)) (hi m (indexOf z m)) := by
  simp [covered, mem_cell]

variable (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]

private lemma gridMass_eq (test : (Fin n → ℝ) → (Fin n → ℝ) → Prop) (m : ℕ) :
    gridMass μ test m = Measure.pi μ (covered test m) := by
  unfold gridMass covered
  rw [measure_biUnion_finset _ (fun k _ => measurable_cell m k)]
  · simp only [cell, Measure.pi_pi]
  · intro k _ l _ hkl
    exact Set.disjoint_left.mpr fun z hk hl =>
      hkl ((mem_cell.mp hk).symm.trans (mem_cell.mp hl))

/- 每个入选的格子都落在目标事件里，目标事件中的每个点也最终会被选中。
   因此点态收敛不需要排除落在格子边界或成本相等超平面上的点。 -/
private lemma grid_estimates (test : (Fin n → ℝ) → (Fin n → ℝ) → Prop)
    (A : Set (Fin n → ℝ))
    (sound : ∀ a b z, a ≤ z → z ≤ b → test a b → z ∈ A)
    (complete : ∀ z ∈ A, ∀ᶠ m in atTop,
      test (lo m (indexOf z m)) (hi m (indexOf z m))) :
    ((∀ m, gridMass μ test m ≤ Measure.pi μ A) ∧
      Tendsto (gridMass μ test) atTop (𝓝 (Measure.pi μ A))) ∧
    ((∀ m, Measure.pi μ Aᶜ ≤ 1 - gridMass μ test m) ∧
      Tendsto (fun m => 1 - gridMass μ test m) atTop (𝓝 (Measure.pi μ Aᶜ))) := by
  have sub (m : ℕ) : covered test m ⊆ A := by
    intro z hz
    have hb := Set.mem_univ_pi.mp (show z ∈ cell m (indexOf z m) from mem_cell.mpr rfl)
    exact sound _ _ z (fun i => (hb i).1) (fun i => (hb i).2.le) (mem_covered.mp hz).2
  have lim (z) : ∀ᶠ m in atTop, z ∈ covered test m ↔ z ∈ A := by
    by_cases hz : z ∈ A
    · filter_upwards [eventually_in_grid z, complete z hz] with m hm ht
      exact iff_of_true (mem_covered.mpr ⟨hm, ht⟩) hz
    · exact Eventually.of_forall fun m => iff_of_false (fun h => hz (sub m h)) hz
  have compl (m : ℕ) : 1 - gridMass μ test m = Measure.pi μ (covered test m)ᶜ := by
    rw [gridMass_eq, prob_compl_eq_one_sub (measurable_covered test m)]
  constructor
  · rw [show gridMass μ test = fun m => Measure.pi μ (covered test m) from
      funext (gridMass_eq μ test)]
    exact ⟨fun m => measure_mono (sub m),
      tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop _
        (measurable_covered test) lim⟩
  · simp_rw [compl]
    refine ⟨fun m => measure_mono (Set.compl_subset_compl.mpr (sub m)),
      tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop _
        (fun m => (measurable_covered test m).compl) ?_⟩
    intro z
    filter_upwards [lim z] with m hm
    exact not_congr hm

variable {F : Finset (Finset (Fin n))} {s t : Finset (Fin n)} {c z : Fin n → ℝ}

private lemma swing_le {a b x y : Fin n → ℝ} (ha : a ≤ x) (hb : y ≤ b) :
    swing s t a b ≤ swing s t x y :=
  sub_le_sub (Finset.sum_le_sum fun i _ => ha i) (Finset.sum_le_sum fun i _ => hb i)

private lemma difference (s t : Finset (Fin n)) (c z : Fin n → ℝ) :
    cost (c + z) s - cost (c + z) t = swing s t z z - (cost c t - cost c s) := by
  simp only [swing, cost, Pi.add_apply, Finset.sum_add_distrib,
    Finset.sum_sdiff_sub_sum_sdiff]
  ring

private lemma loss_iff (hs : s ∈ F) :
    ¬ optimal F s (c + z) ↔ ∃ t ∈ F.erase s, cost c t - cost c s < swing s t z z := by
  constructor
  · intro hn
    have h : ¬ ∀ t ∈ F, cost (c + z) s ≤ cost (c + z) t := fun h => hn ⟨hs, h⟩
    push Not at h
    obtain ⟨t, ht, hlt⟩ := h
    have hne : t ≠ s := by rintro rfl; exact lt_irrefl _ hlt
    exact ⟨t, Finset.mem_erase.mpr ⟨hne, ht⟩,
      sub_pos.mp ((difference s t c z) ▸ (sub_pos.mpr hlt))⟩
  · rintro ⟨t, ht, hlt⟩ h
    have hle := h.2 t (Finset.mem_erase.mp ht).2
    linarith [difference s t c z]

/- 若某个竞争解不比 s 贵，取一个全局极小解。若取到 s，
   该竞争解也达到相同的最小值，故仍然存在另一最优解。 -/
private lemma change_iff (hs : s ∈ F) :
    (∃ t ∈ F, t ≠ s ∧ optimal F t (c + z)) ↔
      ∃ t ∈ F.erase s, cost c t - cost c s ≤ swing s t z z := by
  constructor
  · rintro ⟨t, ht, hne, hopt⟩
    refine ⟨t, Finset.mem_erase.mpr ⟨hne, ht⟩, ?_⟩
    linarith [difference s t c z, hopt.2 s hs]
  · rintro ⟨t, ht, hle⟩
    obtain ⟨hne, htF⟩ := Finset.mem_erase.mp ht
    obtain ⟨u, hu, hmin⟩ := F.exists_min_image (cost (c + z)) ⟨s, hs⟩
    by_cases heq : u = s
    · subst u
      have hts : cost (c + z) t ≤ cost (c + z) s := by linarith [difference s t c z]
      exact ⟨t, htF, hne, htF, fun v hv => hts.trans (hmin v hv)⟩
    · exact ⟨u, hu, heq, hu, hmin⟩

private lemma loss_estimates (hs : s ∈ F) (c : Fin n → ℝ) :
    (∀ m, lossLower F s c μ m ≤ Measure.pi μ {z | ¬ optimal F s (c + z)}) ∧
    Tendsto (lossLower F s c μ) atTop (𝓝 (Measure.pi μ {z | ¬ optimal F s (c + z)})) := by
  refine (grid_estimates μ (fun a b => ∃ t ∈ F.erase s, cost c t - cost c s < swing s t a b)
    {z | ¬ optimal F s (c + z)} ?_ ?_).1
  · rintro a b z haz hzb ⟨t, ht, hlt⟩
    exact (loss_iff hs).mpr ⟨t, ht, hlt.trans_le (swing_le haz hzb)⟩
  · intro z hz
    obtain ⟨t, ht, hlt⟩ := (loss_iff hs).mp hz
    have h := swing_limit (a := fun m => lo m (indexOf z m))
      (b := fun m => hi m (indexOf z m)) (fun i => (corner_limits z i).1)
      (fun i => (corner_limits z i).2) s t
    filter_upwards [h.eventually_const_lt hlt] with m hm
    exact ⟨t, ht, hm⟩

private lemma change_estimates (hs : s ∈ F) (c : Fin n → ℝ) :
    (∀ m, Measure.pi μ {z | ∃ t ∈ F, t ≠ s ∧ optimal F t (c + z)} ≤ changeUpper F s c μ m) ∧
    Tendsto (changeUpper F s c μ) atTop
      (𝓝 (Measure.pi μ {z | ∃ t ∈ F, t ≠ s ∧ optimal F t (c + z)})) := by
  let A := {z | ∃ t ∈ F, t ≠ s ∧ optimal F t (c + z)}
  have he (z) : z ∈ Aᶜ ↔ ∀ t ∈ F.erase s, swing s t z z < cost c t - cost c s := by
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, change_iff hs, not_exists,
      not_and, not_le]
  have h := grid_estimates μ (fun a b => ∀ t ∈ F.erase s, swing s t b a < cost c t - cost c s)
    Aᶜ (by
      intro a b z haz hzb h
      exact (he z).mpr fun t ht => (swing_le hzb haz).trans_lt (h t ht)) (by
      intro z hz
      refine (eventually_all_finset _).mpr fun t ht => ?_
      have hlim := swing_limit (a := fun m => hi m (indexOf z m))
        (b := fun m => lo m (indexOf z m)) (fun i => (corner_limits z i).2)
        (fun i => (corner_limits z i).1) s t
      exact hlim.eventually_lt_const ((he z).mp hz t ht))
  rw [compl_compl] at h
  exact h.2

/- 在 s 的元素上取靠近上端点的扰动，在其余元素上取靠近下端点的扰动。
   只要某个竞争解的成本差严格小于最坏增量差，整个小盒子都会使 s 失优。 -/
private lemma zero_criterion (hs : s ∈ F) (c a b : Fin n → ℝ)
    (hμ : ∀ i, μ i (Set.Icc (a i) (b i)) = 1 ∧
      ∀ ε : ℝ, 0 < ε → 0 < μ i (Set.Icc (a i) (a i + ε)) ∧
        0 < μ i (Set.Icc (b i - ε) (b i))) :
    Measure.pi μ {z | ¬ optimal F s (c + z)} = 0 ↔
      ∀ t ∈ F.erase s, swing s t b a ≤ cost c t - cost c s := by
  constructor
  · intro hzero t ht
    by_contra! hlt
    let δ (m : ℕ) := 1 / ((m : ℝ) + 1)
    have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := swing_limit (x := b) (y := a)
      (a := fun m i => b i - δ m) (b := fun m i => a i + δ m)
      (fun i => by simpa using (tendsto_const_nhds (x := b i)).sub hd)
      (fun i => by simpa using (tendsto_const_nhds (x := a i)).add hd) s t
    obtain ⟨m, hm⟩ := (hlim.eventually_const_lt hlt).exists
    have hp : 0 < δ m := by unfold δ; positivity
    let J (i : Fin n) := if i ∈ s then Set.Icc (b i - δ m) (b i)
                         else Set.Icc (a i) (a i + δ m)
    have hmass : Measure.pi μ (Set.pi Set.univ J) ≠ 0 := by
      rw [Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      unfold J
      split
      · exact ((hμ i).2 _ hp).2.ne'
      · exact ((hμ i).2 _ hp).1.ne'
    have hsub : Set.pi Set.univ J ⊆ {z | ¬ optimal F s (c + z)} := by
      intro z hz
      have hj := Set.mem_univ_pi.mp hz
      refine (loss_iff hs).mpr ⟨t, ht, hm.trans_le ?_⟩
      refine sub_le_sub (Finset.sum_le_sum ?_) (Finset.sum_le_sum ?_)
      · intro i hi
        have h := hj i
        rw [show J i = _ from if_pos (Finset.mem_sdiff.mp hi).1] at h
        exact h.1
      · intro i hi
        have h := hj i
        rw [show J i = _ from if_neg (Finset.mem_sdiff.mp hi).2] at h
        exact h.2
    exact hmass (le_bot_iff.mp ((measure_mono hsub).trans_eq hzero))
  · intro hgap
    let B := Set.pi Set.univ (fun i => Set.Icc (a i) (b i))
    have hm : MeasurableSet B :=
      MeasurableSet.pi (Set.to_countable _) (fun _ _ => measurableSet_Icc)
    have hone : Measure.pi μ B = 1 := by
      unfold B
      rw [Measure.pi_pi]
      exact Finset.prod_eq_one fun i _ => (hμ i).1
    have hsub : {z | ¬ optimal F s (c + z)} ⊆ Bᶜ := by
      intro z hz hb
      obtain ⟨t, ht, hlt⟩ := (loss_iff hs).mp hz
      have hzB := Set.mem_univ_pi.mp hb
      exact hlt.not_ge ((swing_le (fun i => (hzB i).2) (fun i => (hzB i).1)).trans (hgap t ht))
    exact measure_mono_null hsub (by rw [prob_compl_eq_one_sub hm, hone, tsub_self])

end Perturbation

open Perturbation

theorem OMA.solution : type_of% @OMA.S_mo_342160_c2.main := by
  intro n F s c μ hμ hs
  let _ : ∀ i, IsProbabilityMeasure (μ i) := hμ
  obtain ⟨hl, hlim⟩ := loss_estimates μ hs.1 c
  obtain ⟨hu, hulim⟩ := change_estimates μ hs.1 c
  refine ⟨fun m => ⟨hl m, measure_mono ?_, hu m⟩, hlim, hulim, zero_criterion μ hs.1 c⟩
  intro z hz
  obtain ⟨t, ht, hlt⟩ := (loss_iff hs.1).mp hz
  exact (change_iff hs.1).mpr ⟨t, ht, hlt.le⟩
