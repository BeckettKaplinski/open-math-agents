import OMAStatements.S_mo_475982_c2

open Filter Topology Metric

theorem OMA.solution : type_of% @OMA.S_mo_475982_c2.main := by
  intro X inst I U hU
  obtain ⟨n, hn⟩ := hU
  constructor
  · intro h x r hr
    let e : I → ℝ := fun i => 1 / ((n i : ℝ) + 1)
    have he : Tendsto e (U : Filter I) (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hn
    -- 每个坐标选取一对点，误差随超滤子趋于零。
    have pairs (i : I) : ∃ y z : X, dist (x i) y < r ∧ dist (x i) z < r ∧
        2 * r - e i < dist y z := by
      have ep : 0 < e i := by unfold e; positivity
      by_contra! bad
      have b : diam (ball (x i) r) ≤ max 0 (2 * r - e i) := by
        apply diam_le_of_forall_dist_le (le_max_left _ _)
        intro y hy z hz
        exact (bad y z (by simpa [mem_ball, dist_comm] using hy)
          (by simpa [mem_ball, dist_comm] using hz)).trans (le_max_right _ _)
      rw [h _ _ hr] at b
      exact (max_lt (by linarith) (by linarith)).not_ge b
    choose y z hp using pairs
    refine ⟨y, z, ?_, ?_, ?_⟩
    all_goals
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [he.eventually (gt_mem_nhds hδ)] with i hi
      obtain ⟨hy, hz, hdist⟩ := hp i
      have ht := dist_triangle (y i) (x i) (z i)
      rw [dist_comm (y i) (x i)] at ht
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
  · intro h x r hr
    apply le_antisymm
    · apply diam_le_of_forall_dist_le (by positivity)
      intro y hy z hz
      rw [mem_ball] at hy hz
      have ht := dist_triangle y x z
      rw [dist_comm x z] at ht
      linarith
    -- 假设直径偏小，在半直径与 r 之间取 s，使极限点落回原开球。
    by_contra! small
    let D := diam (ball x r)
    have hD : 0 ≤ D := diam_nonneg
    change D < 2 * r at small
    let s := (D + 2 * r) / 4
    have hs : 0 < s := by unfold s; linarith
    have sr : s < r := by unfold s; linarith
    have ds : D < 2 * s := by unfold s; linarith
    obtain ⟨y, z, hy, hz, hyz⟩ := h (fun _ => x) s hs
    obtain ⟨i, yi, zi, sep⟩ := ((hy.eventually (gt_mem_nhds sr)).and
      ((hz.eventually (gt_mem_nhds sr)).and (hyz.eventually (lt_mem_nhds ds)))).exists
    have my : y i ∈ ball x r := by rw [mem_ball, dist_comm]; exact yi
    have mz : z i ∈ ball x r := by rw [mem_ball, dist_comm]; exact zi
    exact (not_lt_of_ge (dist_le_diam_of_mem isBounded_ball my mz)) sep
