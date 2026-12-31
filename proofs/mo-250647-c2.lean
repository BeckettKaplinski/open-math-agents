import OMAStatements.S_mo_250647_c2

open MeasureTheory Set Filter OMA.S_mo_250647_c2
open scoped Topology
noncomputable section
namespace HullGrid

variable {n m : ℕ}

lemma continuous_vol (n : ℕ) : Continuous (hullVolume n) := by
  unfold hullVolume
  dsimp only
  apply Continuous.div_const
  apply Continuous.sqrt
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [Matrix.of_apply]
  fun_prop

lemma cube_meas (n : ℕ) : MeasurableSet (cube n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma cube_mass (n : ℕ) : volume (cube n) = 1 := by
  simp [cube, volume_pi_pi, Real.volume_Ico]

def corner (a : Coord n → Fin m) (i : Coord n) : ℝ := (a i).val / (m : ℝ)

def cell (a : Coord n → Fin m) : Set (Coord n → ℝ) :=
  univ.pi fun i => Ico (corner a i) (((a i).val + 1 : ℝ) / m)

lemma cell_meas (a : Coord n → Fin m) : MeasurableSet (cell a) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

variable [NeZero m]

lemma cell_sub (a : Coord n → Fin m) : cell a ⊆ cube n := by
  intro x hx
  apply mem_univ_pi.mpr
  intro i
  have h := mem_univ_pi.mp hx i
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  refine ⟨le_trans ?_ h.1, lt_of_lt_of_le h.2 ?_⟩
  · unfold corner
    positivity
  · rw [div_le_iff₀ hm, one_mul]
    exact_mod_cast (a i).isLt

lemma mass (a : Coord n → Fin m) :
    (volume.restrict (cube n)).real (cell a) =
      1 / (m : ℝ) ^ Fintype.card (Coord n) := by
  rw [measureReal_def, Measure.restrict_apply (cell_meas a),
    inter_eq_left.mpr (cell_sub a)]
  unfold cell
  rw [volume_pi_pi, ENNReal.toReal_prod]
  have h (i : Coord n) :
      (volume (Ico (corner a i) (((a i).val + 1 : ℝ) / m))).toReal = 1 / (m : ℝ) := by
    rw [← measureReal_def, Real.volume_real_Ico]
    unfold corner
    rw [← sub_div, add_sub_cancel_left, max_eq_left (by positivity)]
  simp_rw [h]
  simp

def approxVol (n m : ℕ) (x : Coord n → ℝ) : ℝ :=
  ∑ a : Coord n → Fin m, (cell a).indicator (fun _ => hullVolume n (corner a)) x

lemma eval_grid (n m : ℕ) [NeZero m] :
    (∫ x in cube n, approxVol n m x) = gridMean n m := by
  have : IsFiniteMeasure (volume.restrict (cube n)) :=
    ⟨by rw [Measure.restrict_apply_univ, cube_mass]; simp⟩
  unfold approxVol gridMean
  rw [integral_finsetSum, Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro a _
    rw [integral_indicator_const _ (cell_meas a), mass, smul_eq_mul]
    unfold corner
    ring
  · intro a _
    exact (integrable_const _).indicator (cell_meas a)

def index (m : ℕ) [NeZero m] (x : Coord n → ℝ) (hx : x ∈ cube n)
    (i : Coord n) : Fin m :=
  ⟨⌊x i * m⌋₊, by
    have h := mem_univ_pi.mp hx i
    have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
    rw [Nat.floor_lt (mul_nonneg h.1 hm.le)]
    exact (mul_lt_mul_of_pos_right h.2 hm).trans_eq (one_mul _)⟩

lemma locate {x : Coord n → ℝ} (hx : x ∈ cube n) (a : Coord n → Fin m) :
    x ∈ cell a ↔ index m x hx = a := by
  rw [cell, mem_univ_pi, funext_iff]
  apply forall_congr'
  intro i
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [mem_Ico, corner, div_le_iff₀ hm, lt_div_iff₀ hm, Fin.ext_iff]
  exact (Nat.floor_eq_iff (mul_nonneg (mem_univ_pi.mp hx i).1 hm.le)).symm

lemma value {x : Coord n → ℝ} (hx : x ∈ cube n) :
    approxVol n m x = hullVolume n (corner (index m x hx)) := by
  unfold approxVol
  rw [Finset.sum_eq_single_of_mem (index m x hx) (Finset.mem_univ _)]
  · exact indicator_of_mem ((locate hx _).mpr rfl) _
  · intro b _ hb
    exact indicator_of_notMem (fun h => hb ((locate hx b).mp h).symm) _

lemma corner_lim {x : Coord n → ℝ} (hx : x ∈ cube n) :
    Tendsto (fun k : ℕ => corner (index (k+1) x hx)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have lower : Tendsto (fun k : ℕ => x i - 1 / (↑k + 1 : ℝ)) atTop (𝓝 (x i)) := by
    simpa using (tendsto_const_nhds (x := x i)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds ?_ ?_
  · intro k
    have h := (mem_univ_pi.mp ((locate hx (index (k+1) x hx)).mpr rfl) i).2
    rw [sub_le_iff_le_add]
    unfold corner
    push_cast at h ⊢
    rw [← add_div]
    exact h.le
  · intro k
    exact (mem_univ_pi.mp ((locate hx (index (k+1) x hx)).mpr rfl) i).1

end HullGrid

open HullGrid

theorem OMA.solution : type_of% @OMA.S_mo_250647_c2.main := by
  intro n
  have : IsFiniteMeasure (volume.restrict (cube n)) :=
    ⟨by rw [Measure.restrict_apply_univ, cube_mass]; simp⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : Coord n → ℝ)) (b := 1)).exists_bound_of_continuousOn
    (continuous_vol n).continuousOn
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [← eval_grid n (_ + 1)]
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const _) ?_ ?_
  · intro k
    unfold approxVol
    exact (Finset.measurable_sum _ fun a _ =>
      measurable_const.indicator (cell_meas a)).aestronglyMeasurable
  · intro k
    filter_upwards [ae_restrict_mem (cube_meas n)] with x hx
    rw [value hx]
    apply hC
    let a := index (k+1) x hx
    have h : x ∈ cell a := (locate hx a).mpr rfl
    constructor
    · intro i
      change 0 ≤ corner a i
      unfold corner
      positivity
    · intro i
      exact (mem_univ_pi.mp h i).1.trans (mem_univ_pi.mp hx i).2.le
  · filter_upwards [ae_restrict_mem (cube_meas n)] with x hx
    simp_rw [value hx]
    exact ((continuous_vol n).tendsto x).comp (corner_lim hx)
