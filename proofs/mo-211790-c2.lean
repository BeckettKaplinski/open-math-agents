import OMAStatements.S_mo_211790_c2

open OMA.S_mo_211790_c2 Filter Topology
open scoped RealInnerProductSpace

namespace FaceSearch
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {s : Finset (Fin n)}
  {x v w : Vec n}

private theorem compactFeasible (A : Matrix (Fin n) (Fin n) ℝ) :
    IsCompact {x | feasible A x} := by
  have he : {x | feasible A x} = Metric.sphere (0 : Vec n) 1 ∩
      {x : Vec n | ∀ i, 0 ≤ x i} ∩ (face A Finset.univ : Set (Vec n)) := by
    ext x
    simp [feasible, face, and_assoc]
  rw [he]
  refine ((isCompact_sphere _ _).inter_right ?_).inter_right
    (face A Finset.univ).closed_of_finiteDimensional
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i)

-- Every direction in the active subspace allows a two-sided perturbation.
private theorem stationary (hx : feasible A x) (hxs : x ∈ face A s)
    (hs : ∀ i ∈ s, 0 < x i)
    (hm : ∀ z ∈ face A s, feasible A z → ⟪v, x⟫ ≤ ⟪v, z⟫) :
    (face A s).starProjection v = ⟪v, x⟫ • x := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((face A s).smul_mem _ hxs)
  intro y hy
  let f : ℝ → Vec n := fun t => x + t • y
  have hf : HasDerivAt f y 0 := by
    simpa [f] using (((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x)
  have h0 : f 0 = x := by simp [f]
  have hn : ‖f 0‖ = 1 := h0 ▸ hx.1
  have hd := hf.norm_sq.sqrt (by simp [hn])
  have hd' : HasDerivAt (fun t => ‖f t‖) ⟪x, y⟫ 0 := by
    simpa [Real.sqrt_sq (norm_nonneg _), h0, hx.1] using hd
  have hp : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 ≤ f t i := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i ∈ s
    · have hc := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).continuousAt.comp
        hf.continuousAt
      exact (hc.eventually (lt_mem_nhds (show 0 < f 0 i by rw [h0]; exact hs i hi))).mono
        fun _ h => le_of_lt h
    · exact Eventually.of_forall fun t => by simp [f, hxs.2 i hi, hy.2 i hi]
  have hl : IsLocalMin (fun t => ⟪v, f t⟫ - ⟪v, x⟫ * ‖f t‖) 0 := by
    filter_upwards [hp, hd'.continuousAt.eventually
      (lt_mem_nhds (show 0 < ‖f 0‖ by rw [hn]; norm_num))] with t ht ht'
    have hpos : 0 < ‖f t‖ := ht'
    have hz := (face A s).smul_mem ‖f t‖⁻¹
      (show f t ∈ face A s from (face A s).add_mem hxs ((face A s).smul_mem t hy))
    have h := hm _ hz ⟨by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne'], fun i => by
        simp only [PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hpos.le) (ht i), hz.1⟩
    rw [real_inner_smul_right, le_inv_mul_iff₀ hpos] at h
    simp only [h0, hx.1, mul_one, sub_self, sub_nonneg]
    rwa [mul_comm]
  have he := hl.hasDerivAt_eq_zero (((hasDerivAt_const (0 : ℝ) v).inner ℝ hf).sub
    (hd'.const_mul ⟪v, x⟫))
  rw [inner_sub_left, real_inner_smul_left]
  simpa using he

private theorem listed (hx : feasible A x) (hv : v = w ∨ v = ones n)
    (hn : ⟪v, x⟫ ≠ 0) (he : (face A s).starProjection v = ⟪v, x⟫ • x) :
    x ∈ candidates A w := by
  classical
  unfold candidates
  refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨v, by simpa using hv, ?_⟩⟩, hx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, he, norm_smul, hx.1, mul_one,
    Real.norm_eq_abs, smul_smul]
  rcases lt_or_gt_of_ne hn with h | h
  · right
    rw [abs_of_neg h, inv_neg, neg_mul, inv_mul_cancel₀ hn, neg_smul, one_smul, neg_neg]
  · left
    rw [abs_of_pos h, inv_mul_cancel₀ hn, one_smul]

private theorem positive_sum (hx : feasible A x) : 0 < ⟪ones n, x⟫ := by
  have h : ∃ i, x i ≠ 0 := by
    by_contra! he
    have hz : x = 0 := by ext i; exact he i
    simpa [hz] using hx.1
  obtain ⟨i, hi⟩ := h
  simpa [PiLp.inner_apply, ones, Real.inner_apply] using
    (Finset.sum_pos' (s := Finset.univ) (f := fun j => x j)
      (fun j _ => hx.2.1 j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (hx.2.1 i) (Ne.symm hi)⟩)

theorem best (w : Vec n) (hne : ∃ x, feasible A x) :
    ∃ x ∈ candidates A w, ∀ y, feasible A y → ⟪w, x⟫ ≤ ⟪w, y⟫ := by
  classical
  have hc : Continuous (fun x => ⟪w, x⟫) := continuous_const.inner continuous_id
  obtain ⟨a, ha, hmin⟩ := (compactFeasible A).exists_isMinOn hne hc.continuousOn
  have hk := (compactFeasible A).inter_right (isClosed_eq hc
    (continuous_const (y := ⟪w, a⟫)))
  obtain ⟨x, ⟨hx, he⟩, hsum⟩ := hk.exists_isMinOn ⟨a, ha, rfl⟩
    (show Continuous (fun z => ⟪ones n, z⟫) from continuous_const.inner continuous_id).continuousOn
  change feasible A x at hx
  change ⟪w, x⟫ = ⟪w, a⟫ at he
  have hm : ∀ y, feasible A y → ⟪w, x⟫ ≤ ⟪w, y⟫ := fun y hy => he.le.trans (hmin hy)
  refine ⟨x, ?_, hm⟩
  let s := Finset.univ.filter fun i => 0 < x i
  have hs : ∀ i ∈ s, 0 < x i := fun _ hi => (Finset.mem_filter.mp hi).2
  have hxs : x ∈ face A s := by
    refine ⟨hx.2.2, fun i hi => le_antisymm ?_ (hx.2.1 i)⟩
    exact le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hp := stationary hx hxs hs (v := w) (fun z _ => hm z)
  by_cases hz : ⟪w, x⟫ = 0
  · refine listed hx (Or.inr rfl) (positive_sum hx).ne' (stationary hx hxs hs ?_)
    intro z hzs hzf
    have ho := (face A s).starProjection_inner_eq_zero w z hzs
    rw [hp, hz, zero_smul, sub_zero] at ho
    exact hsum ⟨hzf, ho.trans (hz.symm.trans he)⟩
  · exact listed hx (Or.inl rfl) hz hp

end FaceSearch

theorem OMA.solution : type_of% @OMA.S_mo_211790_c2.main := by
  intro n A w
  have hf : ∀ x ∈ candidates A w, feasible A x := by
    classical
    intro x hx
    unfold candidates at hx
    exact (Finset.mem_filter.mp hx).2
  constructor
  · constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, hf x hx⟩
    · intro h
      obtain ⟨x, hx, _⟩ := FaceSearch.best w h
      exact ⟨x, hx⟩
  · intro x hx
    refine ⟨hf x hx, ?_, fun h y hy => h y (hf y hy)⟩
    intro h y hy
    obtain ⟨z, hz, hm⟩ := FaceSearch.best (A := A) w ⟨y, hy⟩
    exact (h z hz).trans (hm y hy)
