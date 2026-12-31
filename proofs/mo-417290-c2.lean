import OMAStatements.S_mo_417290_c2

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology Pointwise
open OMA.S_mo_417290_c2
open BoxIntegral.unitPartition

namespace SphereCount

variable {d n : ℕ}

/- 每个样本对应一行。半开立方体使得格点所在的分块也唯一。 -/
noncomputable def row (k : ℕ) (v : Fin (d + 1) → ℤ) : Set (E d) :=
  WithLp.ofLp ⁻¹' (box (k + 1) v : Set (Fin (d + 1) → ℝ))

noncomputable def cell (k : ℕ) (a : Index d n) : Set (Fin n → E d) :=
  univ.pi fun i => row k (a i)

noncomputable def addr (k : ℕ) (x : Fin n → E d) : Index d n :=
  fun i => index (k + 1) (x i).ofLp

noncomputable def cover (d n : ℕ) (r : ℝ) (k : ℕ) : Set (Fin n → E d) :=
  ⋃ a ∈ hits d n r k, cell k a

lemma row_meas (k : ℕ) (v : Fin (d + 1) → ℤ) : MeasurableSet (row k v) :=
  (PiLp.volume_preserving_ofLp _).measurable (box (k + 1) v).measurableSet_coe

lemma cell_meas (k : ℕ) (a : Index d n) : MeasurableSet (cell k a) :=
  MeasurableSet.univ_pi fun i => row_meas k (a i)

lemma cover_meas (d n : ℕ) (r : ℝ) (k : ℕ) : MeasurableSet (cover d n r k) :=
  (hits d n r k).finite_toSet.measurableSet_biUnion fun a _ => cell_meas k a

lemma cell_iff {x : Fin n → E d} {k : ℕ} {a : Index d n} :
    x ∈ cell k a ↔ addr k x = a := by
  rw [cell, mem_univ_pi, funext_iff]
  exact forall_congr' fun i => mem_box_iff_index

lemma cover_iff {x : Fin n → E d} {r : ℝ} {k : ℕ} :
    x ∈ cover d n r k ↔ addr k x ∈ hits d n r k := by
  simp [cover, cell_iff]

lemma row_vol (k : ℕ) (v : Fin (d + 1) → ℤ) :
    volume (row k v) = 1 / (↑(k + 1 : ℕ) : ℝ≥0∞) ^ (d + 1) := by
  unfold row
  rw [(PiLp.volume_preserving_ofLp _).measure_preimage
      (box (k + 1) v).measurableSet_coe.nullMeasurableSet, volume_box, Fintype.card_fin]

lemma cell_vol (k : ℕ) (a : Index d n) :
    volume (cell k a) = (1 / (↑(k + 1 : ℕ) : ℝ≥0∞) ^ (d + 1)) ^ n := by
  rw [cell, volume_pi_pi]
  simp only [row_vol, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma upper_eq (d n : ℕ) (r : ℝ) (k : ℕ) :
    upper d n r k = volume (cover d n r k) / ballVolume d ^ n := by
  have hd : (↑(hits d n r k) : Set (Index d n)).PairwiseDisjoint (cell k) := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr fun _ hx hy => hab ((cell_iff.mp hx).symm.trans (cell_iff.mp hy))
  unfold upper cover
  rw [measure_biUnion_finset hd (fun a _ => cell_meas k a)]
  simp only [cell_vol, Finset.sum_const, nsmul_eq_mul]

lemma addr_bounds (k : ℕ) (x : Fin n → E d) (hx : ∀ i, ‖x i‖ ≤ 1) :
    addr k x ∈ Finset.Icc (fun _ _ => -(k : ℤ) - 2) (fun _ _ => (k : ℤ)) := by
  have h (i : Fin n) (j : Fin (d + 1)) :
      -(k : ℤ) - 2 ≤ addr k x i j ∧ addr k x i j ≤ (k : ℤ) := by
    have h1 : |(x i).ofLp j| ≤ 1 := (PiLp.norm_apply_le (x i) j).trans (hx i)
    obtain ⟨hl, hu⟩ := abs_le.mp h1
    have hp : 0 ≤ (↑(k + 1 : ℕ) : ℝ) := by positivity
    have h2 : -(k : ℤ) - 1 ≤ ⌈(↑(k + 1 : ℕ) : ℝ) * (x i).ofLp j⌉ := by
      rw [Int.le_ceil_iff]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hl hp]
    have h3 : ⌈(↑(k + 1 : ℕ) : ℝ) * (x i).ofLp j⌉ ≤ (k : ℤ) + 1 := by
      rw [Int.ceil_le]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hu hp]
    simp only [addr, index_apply]
    omega
  exact Finset.mem_Icc.mpr ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩

lemma near (k : ℕ) (x : Fin n → E d) (i : Fin n) :
    dist (vertex k (addr k x) i) (x i) ≤ tolerance d k := by
  let M : ℝ := ↑(k + 1 : ℕ)
  have hM : 0 < M := by unfold M; positivity
  have h (j : Fin (d + 1)) : dist ((vertex k (addr k x) i).ofLp j) ((x i).ofLp j) ≤ 1 / M := by
    have hc : (x i).ofLp ∈ box (k + 1) (addr k x i) := mem_box_iff_index.mpr rfl
    obtain ⟨hl, hu⟩ := (BoxIntegral.unitPartition.mem_box_iff.mp hc) j
    change (addr k x i j : ℝ) / M < (x i).ofLp j at hl
    change (x i).ofLp j ≤ ((addr k x i j : ℝ) + 1) / M at hu
    change dist (((addr k x i j : ℝ) + 1) / M) ((x i).ofLp j) ≤ 1 / M
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu), add_div]
    linarith
  rw [EuclideanSpace.dist_eq]
  calc
    _ ≤ Real.sqrt (∑ _j : Fin (d + 1), (1 / M) ^ 2) :=
      Real.sqrt_le_sqrt <| Finset.sum_le_sum fun j _ => pow_le_pow_left₀ dist_nonneg (h j) 2
    _ = tolerance d k := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rfl

lemma tol_limit (d : ℕ) : Tendsto (tolerance d) atTop (𝓝 0) := by
  unfold tolerance
  simpa only [Nat.cast_add, Nat.cast_one, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.sqrt (↑(d + 1 : ℕ) : ℝ))

/- 用两个半径清除归一化中的分母。 -/
lemma scaled_dist (x y : E d) :
    dist (‖y‖ • x) (‖x‖ • y) =
      ‖x‖ * ‖y‖ * dist (NormedSpace.normalize x) (NormedSpace.normalize y) := by
  have hx : (‖x‖ * ‖y‖) • NormedSpace.normalize x = ‖y‖ • x := by
    rw [mul_comm, mul_smul, NormedSpace.norm_smul_normalize]
  have hy : (‖x‖ * ‖y‖) • NormedSpace.normalize y = ‖x‖ • y := by
    rw [mul_smul, NormedSpace.norm_smul_normalize]
  rw [← hx, ← hy, dist_smul₀, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

lemma origin_vertex {x : Fin n → E d} {i : Fin n} (k : ℕ) (h : x i = 0) :
    vertex k (addr k x) i = 0 := by
  ext j
  simp [vertex, addr, index_apply, h]

lemma radial_error {x u : E d} {e : ℝ} (hx : x ≠ 0) (hu : dist u x ≤ e) :
    dist u (‖u‖ • NormedSpace.normalize x) ≤ 2 * e := by
  have h : dist (‖x‖ • NormedSpace.normalize x) (‖u‖ • NormedSpace.normalize x) ≤ e := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, NormedSpace.norm_normalize hx, mul_one,
      Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le x u).trans (by rwa [← dist_eq_norm, dist_comm])
  rw [NormedSpace.norm_smul_normalize] at h
  exact (dist_triangle u x _).trans (by linarith)

lemma pair_bound {x y u v : E d} {e r : ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hu : dist u x ≤ e) (hv : dist v y ≤ e)
    (h : dist (NormedSpace.normalize x) (NormedSpace.normalize y) ≤ r) :
    dist (‖v‖ • u) (‖u‖ • v) ≤ ‖u‖ * ‖v‖ * r + 2 * e * (‖u‖ + ‖v‖) := by
  let X := NormedSpace.normalize x
  let Y := NormedSpace.normalize y
  have h1 : dist (‖v‖ • u) ((‖u‖ * ‖v‖) • X) ≤ ‖v‖ * (2 * e) := by
    rw [mul_comm ‖u‖, mul_smul, dist_smul₀, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (radial_error hx hu) (norm_nonneg _)
  have h2 : dist ((‖u‖ * ‖v‖) • X) ((‖u‖ * ‖v‖) • Y) ≤ ‖u‖ * ‖v‖ * r := by
    rw [dist_smul₀, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have h3 : dist ((‖u‖ * ‖v‖) • Y) (‖u‖ • v) ≤ ‖u‖ * (2 * e) := by
    rw [dist_comm, mul_smul, dist_smul₀, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (radial_error hy hv) (norm_nonneg _)
  exact (dist_triangle4 _ ((‖u‖ * ‖v‖) • X) ((‖u‖ * ‖v‖) • Y) _).trans
    ((add_le_add (add_le_add h1 h2) h3).trans_eq (by ring))

lemma fits_zero_iff {r : ℝ} {x : Fin n → E d} :
    fits r 0 x ↔ (∀ i, ‖x i‖ ≤ 1) ∧ ∀ i j,
      ‖x i‖ * ‖x j‖ * dist (NormedSpace.normalize (x i)) (NormedSpace.normalize (x j)) ≤
        ‖x i‖ * ‖x j‖ * r := by
  simp only [fits, add_zero, mul_zero, zero_mul, scaled_dist]

lemma included (r : ℝ) (k : ℕ) :
    {x : Fin n → E d | fits r 0 x} ⊆ cover d n r k := by
  classical
  intro x hx
  obtain ⟨hb, hp⟩ := fits_zero_iff.mp hx
  rw [cover_iff, hits, Finset.mem_filter]
  refine ⟨addr_bounds k x hb, ?_, ?_⟩
  · intro i
    exact (norm_le_norm_add_const_of_dist_le (near k x i)).trans (add_le_add_left (hb i) _)
  · intro i j
    have he : 0 ≤ tolerance d k := by unfold tolerance; positivity
    by_cases hi : x i = 0
    · rw [origin_vertex k hi]
      simp only [norm_zero, smul_zero, zero_smul, dist_self, zero_mul, zero_add]
      positivity
    by_cases hj : x j = 0
    · rw [origin_vertex k hj]
      simp only [norm_zero, smul_zero, zero_smul, dist_self, mul_zero, zero_mul, zero_add, add_zero]
      positivity
    exact pair_bound hi hj (near k x i) (near k x j)
      ((mul_le_mul_iff_right₀ (mul_pos (norm_pos_iff.mpr hi) (norm_pos_iff.mpr hj))).mp (hp i j))

/- 检验条件对误差和顶点联合闭。因而任何不合格的样本最终都会被排除。 -/
lemma fits_closed (d n : ℕ) (r : ℝ) :
    IsClosed {p : ℝ × (Fin n → E d) | fits r p.1 p.2} := by
  simp only [fits, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => ?_)
    (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_le (by fun_prop) (by fun_prop)

lemma approx_limit (x : Fin n → E d) :
    Tendsto (fun k => (tolerance d k, vertex k (addr k x))) atTop (𝓝 (0, x)) := by
  refine (tol_limit d).prodMk_nhds (tendsto_pi_nhds.mpr fun i => ?_)
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tol_limit d)
    (fun _ => dist_nonneg) (fun k => near k x i)

lemma cover_limit (d n : ℕ) (r : ℝ) :
    Tendsto (fun k => volume (cover d n r k)) atTop
      (𝓝 (volume {x : Fin n → E d | fits r 0 x})) := by
  classical
  have test (x : Fin n → E d) (k : ℕ) (hx : x ∈ cover d n r k) :
      fits r (tolerance d k) (vertex k (addr k x)) :=
    (Finset.mem_filter.mp (cover_iff.mp hx)).2
  refine tendsto_measure_of_tendsto_indicator atTop (cover_meas d n r)
    (B := closedBall (0 : Fin n → E d) 3) measurableSet_closedBall
    measure_closedBall_lt_top.ne ?_ ?_
  · filter_upwards [(tol_limit d).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with k hk
    intro x hx
    rw [closedBall_pi _ (by norm_num : (0 : ℝ) ≤ 3), mem_univ_pi]
    intro i
    change x i ∈ closedBall (0 : E d) 3
    rw [mem_closedBall_zero_iff]
    have h := norm_le_norm_add_const_of_dist_le ((dist_comm _ _).trans_le (near k x i))
    have hb := (test x k hx).1 i
    change tolerance d k < 1 at hk
    linarith
  · intro x
    by_cases hx : fits r 0 x
    · exact Eventually.of_forall fun k => iff_of_true (included r k hx) hx
    · have h : ∀ᶠ k in atTop, ¬ fits r (tolerance d k) (vertex k (addr k x)) :=
        (approx_limit x).eventually ((fits_closed d n r).isOpen_compl.eventually_mem
          (x := (0, x)) hx)
      exact h.mono fun k hk => iff_of_false (fun hmem => hk (test x k hmem)) hx

/- 单位球的径向投影给出归一化球面测度。 -/
lemma vol_unit (d : ℕ) : volume (ball (0 : E d) 1) = ballVolume d := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  rfl

lemma vol_ne (d : ℕ) : ballVolume d ≠ 0 := by
  rw [← vol_unit]
  exact (measure_ball_pos volume _ one_pos).ne'

lemma vol_fin (d : ℕ) : ballVolume d ≠ ∞ := ENNReal.ofReal_ne_top

lemma meas_dir (d : ℕ) : Measurable (NormedSpace.normalize : E d → E d) := by
  unfold NormedSpace.normalize
  fun_prop

lemma cone (s : Set (E d)) :
    volume ((NormedSpace.normalize ⁻¹' s) ∩ ball (0 : E d) 1) =
      volume (Ioo (0 : ℝ) 1 • (Subtype.val '' ((Subtype.val : S d → E d) ⁻¹' s))) := by
  apply measure_congr
  filter_upwards [show ∀ᵐ x : E d ∂volume, x ≠ 0 from
    compl_mem_ae_iff.mpr (measure_singleton 0)] with x hx
  apply propext
  change x ∈ (NormedSpace.normalize ⁻¹' s) ∩ ball (0 : E d) 1 ↔
    x ∈ Ioo (0 : ℝ) 1 • (Subtype.val '' ((Subtype.val : S d → E d) ⁻¹' s))
  rw [mem_inter_iff, mem_preimage, mem_ball_zero_iff]
  constructor
  · rintro ⟨hs, hb⟩
    have hn : NormedSpace.normalize x ∈ S d := by
      rw [mem_sphere_zero_iff_norm, NormedSpace.norm_normalize hx]
    exact ⟨‖x‖, ⟨norm_pos_iff.mpr hx, hb⟩, NormedSpace.normalize x,
      ⟨⟨_, hn⟩, hs, rfl⟩, NormedSpace.norm_smul_normalize x⟩
  · rintro ⟨t, ⟨ht, ht'⟩, _, ⟨u, hu, rfl⟩, rfl⟩
    have hn : ‖(u : E d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    rw [NormedSpace.normalize_smul_of_pos ht, NormedSpace.normalize_eq_self_of_norm_eq_one hn,
      norm_smul, Real.norm_of_nonneg ht.le, hn, mul_one]
    exact ⟨hu, ht'⟩

lemma direction_law (d : ℕ) :
    (volume.restrict (ball (0 : E d) 1)).map NormedSpace.normalize =
      ballVolume d • (uniform d).map (Subtype.val : S d → E d) := by
  ext s hs
  have h0 : (↑(Module.finrank ℝ (E d)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have ht : (↑(Module.finrank ℝ (E d)) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  rw [Measure.map_apply (meas_dir d) hs, Measure.restrict_apply ((meas_dir d) hs), cone,
    Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_subtype_coe hs,
    uniform, ProbabilityTheory.cond_apply MeasurableSet.univ, univ_inter,
    Measure.toSphere_apply_univ, Measure.toSphere_apply' _ (measurable_subtype_coe hs),
    vol_unit, ENNReal.mul_inv (.inl h0) (.inl ht), mul_comm _ (ballVolume d)⁻¹,
    mul_assoc (ballVolume d)⁻¹, ENNReal.inv_mul_cancel_left h0 ht,
    ENNReal.mul_inv_cancel_left (vol_ne d) (vol_fin d)]

lemma joint_law (d n : ℕ) :
    (volume.restrict (ball (0 : Fin n → E d) 1)).map
      (fun x i => NormedSpace.normalize (x i)) =
    ballVolume d ^ n • (Measure.pi fun _ : Fin n => uniform d).map
      (fun x i => (x i : E d)) := by
  let : IsFiniteMeasure (volume.restrict (ball (0 : E d) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (uniform d) := by unfold uniform; infer_instance
  rw [ball_pi _ one_pos, volume_pi, Measure.restrict_pi_pi]
  change (Measure.pi fun _ : Fin n => volume.restrict (ball (0 : E d) 1)).map
    (fun x i => NormedSpace.normalize (x i)) = _
  rw [Measure.pi_map_pi (f := fun _ : Fin n => (NormedSpace.normalize : E d → E d))
        (fun _ => (meas_dir d).aemeasurable),
    Measure.pi_map_pi (f := fun _ : Fin n => (Subtype.val : S d → E d))
        (fun _ => measurable_subtype_coe.aemeasurable)]
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [direction_law, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma region_ae (d n : ℕ) (r : ℝ) :
    {x : Fin n → E d | fits r 0 x} =ᵐ[volume]
    (((fun (x : Fin n → E d) i => NormedSpace.normalize (x i)) ⁻¹'
      {y : Fin n → E d | ∀ i j, dist (y i) (y j) ≤ r}) ∩ ball 0 1 : Set (Fin n → E d)) := by
  have hn : ∀ᵐ x : Fin n → E d ∂volume, ∀ i, x i ≠ 0 :=
    ae_all_iff.mpr fun i => Measure.ae_eval_ne (fun _ : Fin n => (volume : Measure (E d))) i 0
  have hb : ∀ᵐ x : Fin n → E d ∂volume, ∀ i, ‖x i‖ ≠ 1 := by
    refine ae_all_iff.mpr fun i => ?_
    have h : ∀ᵐ u : E d ∂volume, ‖u‖ ≠ 1 := by
      simpa only [mem_sphere_zero_iff_norm] using
        (show ∀ᵐ u : E d ∂volume, u ∉ sphere (0 : E d) 1 from
          compl_mem_ae_iff.mpr (volume.addHaar_sphere _ _))
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (volume : Measure (E d)))
      (i := i)).eventually h
  rw [ball_pi _ one_pos]
  filter_upwards [hn, hb] with x hx hb'
  apply propext
  change fits r 0 x ↔ (∀ i j, dist (NormedSpace.normalize (x i))
    (NormedSpace.normalize (x j)) ≤ r) ∧ x ∈ univ.pi (fun _ => ball (0 : E d) 1)
  rw [fits_zero_iff, mem_univ_pi, and_comm]
  refine and_congr (forall_congr' fun i => forall_congr' fun j => ?_)
    (forall_congr' fun i => ?_)
  · exact mul_le_mul_iff_right₀ (mul_pos (norm_pos_iff.mpr (hx i)) (norm_pos_iff.mpr (hx j)))
  · rw [mem_ball_zero_iff]
    exact ⟨fun h => h.lt_of_ne (hb' i), le_of_lt⟩

lemma region_volume (d n : ℕ) (r : ℝ) :
    volume {x : Fin n → E d | fits r 0 x} = ballVolume d ^ n * probability d n r := by
  let A : Set (Fin n → E d) := {y | ∀ i j, dist (y i) (y j) ≤ r}
  have hA : MeasurableSet A := by
    apply IsClosed.measurableSet
    simp only [A, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (by fun_prop) continuous_const
  have hN : Measurable (fun (x : Fin n → E d) i => NormedSpace.normalize (x i)) :=
    measurable_pi_lambda _ fun i => (meas_dir d).comp (measurable_pi_apply i)
  have hV : Measurable (fun (x : Fin n → S d) i => (x i : E d)) :=
    measurable_pi_lambda _ fun i => measurable_subtype_coe.comp (measurable_pi_apply i)
  have h := congrArg (fun μ : Measure (Fin n → E d) => μ A) (joint_law d n)
  rw [Measure.map_apply hN hA, Measure.restrict_apply (hN hA), Measure.smul_apply,
    smul_eq_mul, Measure.map_apply hV hA] at h
  exact (measure_congr (region_ae d n r)).trans h

lemma exact_ratio (d n : ℕ) (r : ℝ) :
    volume {x : Fin n → E d | fits r 0 x} / ballVolume d ^ n = probability d n r := by
  rw [region_volume, mul_comm, ENNReal.mul_div_cancel_right (pow_ne_zero _ (vol_ne d))
    (ENNReal.pow_ne_top (vol_fin d))]

lemma upper_limit (d n : ℕ) (r : ℝ) :
    Tendsto (upper d n r) atTop (𝓝 (probability d n r)) := by
  have h := ENNReal.Tendsto.div_const (cover_limit d n r)
    (Or.inr (pow_ne_zero n (vol_ne d)))
  rw [exact_ratio] at h
  exact h.congr (fun k => (upper_eq d n r k).symm)

/- 以首点为中心的球冠给出不依赖格点枚举的显式估计。 -/
lemma unif_prob (d : ℕ) : IsProbabilityMeasure (uniform d) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure
  rw [Measure.toSphere_apply_univ, vol_unit]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (vol_ne d)

lemma full (d n : ℕ) {r : ℝ} (hr : 2 ≤ r) : probability d n r = 1 := by
  let : IsProbabilityMeasure (uniform d) := unif_prob d
  have h : {x : Fin n → S d | ∀ i j, dist (x i) (x j) ≤ r} = univ := by
    apply eq_univ_of_forall
    intro x i j
    change dist (x i : E d) (x j : E d) ≤ r
    refine (dist_triangle _ 0 _).trans ?_
    rw [dist_zero_right, dist_zero_left, mem_sphere_zero_iff_norm.mp (x i).property,
      mem_sphere_zero_iff_norm.mp (x j).property, one_add_one_eq_two]
    exact hr
  rw [probability, h, measure_univ]

lemma cap_lower (x : S d) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 2) :
    ENNReal.ofReal (t / 4) ^ (d + 1) ≤ uniform d (ball x t) := by
  let μ := (volume : Measure (E d)).toSphere
  have hp : μ univ ≠ 0 := by
    rw [show μ = (volume : Measure (E d)).toSphere from rfl, Measure.toSphere_apply_univ, vol_unit]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (vol_ne d)
  have hc : μ univ * ENNReal.ofReal (t / 4) ^ (d + 1) ≤ μ (ball x t) := by
    have h := volume.toSphereBallBound_mul_measure_unitBall_le_toSphere_ball ht x
    have hmin : min (Real.toNNReal t) 2 = Real.toNNReal t :=
      min_eq_left (by simpa using Real.toNNReal_monotone ht')
    unfold μ
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    unfold Measure.toSphereBallBound at h
    rw [finrank_euclideanSpace_fin, if_pos (show d + 1 ≠ 0 ∧ 0 < t from ⟨by omega, ht⟩)] at h
    simp only [hmin, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_pow,
      ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0), ENNReal.ofNNReal_toNNReal,
      ENNReal.coe_ofNat] at h
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4), ENNReal.ofReal_ofNat,
      mul_right_comm]
    exact h
  rw [uniform, ProbabilityTheory.cond_apply MeasurableSet.univ, univ_inter]
  exact (ENNReal.inv_mul_cancel_left hp (measure_ne_top μ univ)).symm.le.trans
    (mul_le_mul_right hc _)

lemma cap_upper (x : S d) {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    uniform d (closedBall x r) ≤ 1 - ENNReal.ofReal ((2 - r) / 4) ^ (d + 1) := by
  let : IsProbabilityMeasure (uniform d) := unif_prob d
  let y : S d := ⟨-(x : E d), by
    rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp x.property]⟩
  have hxy : dist x y = 2 := by
    change dist (x : E d) (-(x : E d)) = 2
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, mem_sphere_zero_iff_norm.mp x.property,
      mul_one, Real.norm_of_nonneg (by norm_num)]
  have hsub : closedBall x r ⊆ (ball y (2 - r))ᶜ := by
    intro z hz h
    rw [mem_closedBall, dist_comm] at hz
    rw [mem_ball] at h
    linarith [dist_triangle x z y]
  refine (measure_mono hsub).trans ?_
  rw [prob_compl_eq_one_sub measurableSet_ball]
  exact tsub_le_tsub_left (cap_lower y (sub_pos.mpr hr') (by linarith)) _

lemma star (d n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin (n + 1) => uniform d) {x | ∀ j, dist (x j) (x 0) ≤ t} =
      ∫⁻ u, uniform d (closedBall u t) ^ n ∂uniform d := by
  let : IsProbabilityMeasure (uniform d) := unif_prob d
  let B : Set (S d × (Fin n → S d)) := {p | ∀ j, dist (p.2 j) p.1 ≤ t}
  have hm : MeasurableSet B := by
    apply IsClosed.measurableSet
    simp only [B, Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const
  have he : {x : Fin (n + 1) → S d | ∀ j, dist (x j) (x 0) ≤ t} =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => S d) 0) ⁻¹' B := by
    ext x
    change (∀ j, dist (x j) (x 0) ≤ t) ↔
      (∀ j, dist (x ((0 : Fin (n + 1)).succAbove j)) (x 0) ≤ t)
    rw [(0 : Fin (n + 1)).forall_iff_succAbove, dist_self, and_iff_right ht]
  rw [he, (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => uniform d) 0
    ).measure_preimage_equiv B, Measure.prod_apply hm]
  apply lintegral_congr
  intro u
  have hf : Prod.mk u ⁻¹' B = univ.pi (fun _ : Fin n => closedBall u t) := by
    ext y
    rw [mem_univ_pi]
    rfl
  rw [hf, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma estimates (d n : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    (ENNReal.ofReal (r / 8) ^ (d + 1)) ^ n ≤ probability d (n + 1) r ∧
    probability d (n + 1) r ≤ (1 - ENNReal.ofReal ((2 - r) / 4) ^ (d + 1)) ^ n := by
  let : IsProbabilityMeasure (uniform d) := unif_prob d
  let L := ENNReal.ofReal (r / 8) ^ (d + 1)
  let U := 1 - ENNReal.ofReal ((2 - r) / 4) ^ (d + 1)
  constructor
  · calc
      _ = ∫⁻ _ : S d, L ^ n ∂uniform d := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ u, uniform d (closedBall u (r / 2)) ^ n ∂uniform d := by
        refine lintegral_mono fun u => pow_le_pow_left' ?_ n
        have h := cap_lower u (half_pos hr) (by linarith)
        rw [show r / 2 / 4 = r / 8 by ring] at h
        exact h.trans (measure_mono ball_subset_closedBall)
      _ ≤ probability d (n + 1) r := by
        rw [← star d n (half_pos hr).le]
        apply measure_mono
        intro x hx i j
        have hi := hx i
        have hj := hx j
        linarith [dist_triangle (x i) (x 0) (x j), dist_comm (x 0) (x j)]
  · calc
      probability d (n + 1) r ≤ ∫⁻ u, uniform d (closedBall u r) ^ n ∂uniform d := by
        rw [← star d n hr.le]
        exact measure_mono fun x hx j => hx j 0
      _ ≤ ∫⁻ _ : S d, U ^ n ∂uniform d :=
        lintegral_mono fun u => pow_le_pow_left' (cap_upper u hr hr') n
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]

end SphereCount

open SphereCount

theorem OMA.solution : type_of% @OMA.S_mo_417290_c2.main := by
  intro d n hn r hr
  have h := upper_limit d n r
  refine ⟨le_antisymm (le_iInf fun k => ?_) ?_, h, full d n, ?_⟩
  · rw [← exact_ratio, upper_eq]
    exact ENNReal.div_le_div_right (measure_mono (included r k)) _
  · exact ge_of_tendsto h (Eventually.of_forall fun k => iInf_le (upper d n r) k)
  · cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ m => exact estimates d m hr
