import OMAStatements.S_mo_168714_c2

open Filter Topology
namespace OMA.S_mo_168714_c2
noncomputable section

private lemma scan_le {α : Type} (f : α → ℝ) (a : α) (l : List α) :
    ∀ b ∈ l, f (scan f a l) ≤ f b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro b hb
    rw [scan]
    simp only [List.mem_cons] at hb
    split
    · rcases hb with rfl | hb
      · exact le_rfl
      · exact le_trans (by assumption) (ih b hb)
    · rename_i h
      rcases hb with rfl | hb
      · exact le_of_not_ge h
      · exact ih b hb

variable {n : ℕ} {A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ}

private lemma best (k : ℕ) (g : Grid n k) :
    loss A (solve A k) ≤ loss A (point A k g) :=
  scan_le (fun t => loss A (point A k t)) (0, 0) Finset.univ.toList g (by simp)

private lemma rad (h : ∀ i j, 0 < A i j) :
    0 < radius A ∧ ∀ i j, (n : ℝ) + 2 ≤ radius A * A i j := by
  let f := fun ij : Fin (n+1) × Fin (n+1) => A ij.1 ij.2
  let m := Finset.univ.inf' Finset.univ_nonempty f
  have hm : 0 < m := (Finset.lt_inf'_iff _).2 fun ij _ => h _ _
  have hr : 0 < radius A := div_pos (by positivity) hm
  refine ⟨hr, fun i j => ?_⟩
  have hl : m ≤ A i j := Finset.inf'_le f (Finset.mem_univ (i,j))
  exact le_trans (le_of_eq (div_mul_cancel₀ _ hm.ne').symm) (mul_le_mul_of_nonneg_left hl hr.le)

private lemma roundDown (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ i : Fin (k+2), (i.val : ℝ) / (k+1 : ℝ) ≤ x ∧
      x - (i.val : ℝ) / (k+1 : ℝ) ≤ 1 / (k+1 : ℝ) := by
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hb : ⌊x * (k+1 : ℝ)⌋₊ ≤ k+1 := Nat.floor_le_of_le (by
    push_cast
    simpa using mul_le_mul_of_nonneg_right hx' hk.le)
  refine ⟨⟨_, Nat.lt_succ_of_le hb⟩, (div_le_iff₀ hk).2 (Nat.floor_le (by positivity)), ?_⟩
  dsimp only
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hk, add_comm (1 : ℝ)]
  exact (Nat.lt_floor_add_one _).le

private lemma entryBound (p : Scales n) (hp : loss A p ≤ ((n : ℝ)+1)^2)
    (i j : Fin (n+1)) : |p.1 i * A i j * p.2 j| ≤ (n : ℝ)+2 := by
  have he : (p.1 i * A i j * p.2 j - 1)^2 ≤ loss A p := by
    unfold loss
    apply le_trans _ (Finset.single_le_sum (f := fun u => ∑ v, (p.1 u * A u v * p.2 v - 1)^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun v => (p.1 i * A i v * p.2 v - 1)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have ht := abs_le_of_sq_le_sq' (he.trans hp) (by positivity)
  rw [abs_le]
  constructor <;> linarith

private lemma normalizePair (h : ∀ i j, 0 < A i j) (p : Scales n) :
    ∃ x y : Fin (n+1) → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ loss A (fun i => radius A * x i, y) ≤ loss A p := by
  obtain ⟨hr, hb⟩ := rad h
  have hz : loss A (fun _ => radius A * 0, fun _ => 0) = ((n : ℝ)+1)^2 := by
    simp [loss, pow_two]; ring
  by_cases hp : loss A p ≤ ((n : ℝ)+1)^2
  swap
  · exact ⟨fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ => ⟨le_rfl, zero_le_one⟩, hz.le.trans (le_of_not_ge hp)⟩
  obtain ⟨l, _, hl⟩ := Finset.univ.exists_max_image (fun j => |p.2 j|) Finset.univ_nonempty
  let M := |p.2 l|
  have hm : ∀ j, |p.2 j| ≤ M := fun j => hl j (Finset.mem_univ _)
  rcases (abs_nonneg (p.2 l)).eq_or_lt with he | hM
  · have hy : ∀ j, p.2 j = 0 := fun j => abs_nonpos_iff.mp ((hm j).trans he.ge)
    refine ⟨fun _ => 0, fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp [loss, hy]
  change 0 < M at hM
  refine ⟨fun i => |p.1 i| * M / radius A, fun j => |p.2 j| / M,
    fun i => ⟨by positivity, ?_⟩, fun j => ⟨by positivity, (div_le_one hM).2 (hm j)⟩, ?_⟩
  · apply (div_le_one hr).2
    apply le_of_mul_le_mul_right _ (h i l)
    have ht := (entryBound p hp i l).trans (hb i l)
    rw [abs_mul, abs_mul, abs_of_pos (h i l), mul_right_comm] at ht
    exact ht
  unfold loss
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  dsimp only
  have he : radius A * (|p.1 i| * M / radius A) * A i j * (|p.2 j| / M) =
      |p.1 i * A i j * p.2 j| := by
    rw [abs_mul, abs_mul, abs_of_pos (h i j)]
    field_simp
  rw [he]
  nlinarith only [sq_abs (p.1 i * A i j * p.2 j), le_abs_self (p.1 i * A i j * p.2 j)]

private lemma cell {u v x y c e : ℝ} (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hux : u ≤ x) (hvy : v ≤ y)
    (hx : x ≤ 1) (hy : y ≤ 1) (hd : x-u ≤ e) (hf : y-v ≤ e) :
    (c * (u*v) - 1)^2 ≤ (c * (x*y) - 1)^2 + 4*c*e := by
  have h₁ : u*v ≤ x*y := mul_le_mul hux hvy hv (hu.trans hux)
  have h₂ : x*y - u*v ≤ 2*e := by
    linarith [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hux),
      mul_le_mul_of_nonneg_right (hux.trans hx) (sub_nonneg.mpr hvy)]
  have hs := pow_le_pow_left₀ (show 0 ≤ c * (u*v) by positivity)
    (mul_le_mul_of_nonneg_left h₁ hc) 2
  linarith only [hs, mul_le_mul_of_nonneg_left h₂ hc]

private lemma estimate (h : ∀ i j, 0 < A i j) (k : ℕ) (p : Scales n) :
    loss A (solve A k) ≤ loss A p + errorConstant A / (k + 1 : ℝ) := by
  obtain ⟨x, y, hx, hy, hp⟩ := normalizePair h p
  choose u hu hdu using fun i => roundDown k (x i) (hx i).1 (hx i).2
  choose v hv hdv using fun j => roundDown k (y j) (hy j).1 (hy j).2
  apply (best (A := A) k (u,v)).trans
  apply le_trans _ (add_le_add_left hp _)
  unfold loss errorConstant
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  dsimp [point]
  have ht := cell (mul_nonneg (rad h).1.le (h i j).le) (by positivity) (by positivity)
    (hu i) (hv j) (hx i).2 (hy j).2 (hdu i) (hdv j)
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [ht]

private lemma gridUnit {k : ℕ} (a : Fin (k+2)) :
    0 ≤ (a.val : ℝ) / (k+1 : ℝ) ∧ (a.val : ℝ) / (k+1 : ℝ) ≤ 1 := by
  refine ⟨by positivity, (div_le_one (by positivity : 0 < (k : ℝ)+1)).2 ?_⟩
  exact_mod_cast Nat.le_of_lt_succ a.isLt

private lemma bounded (h : ∀ i j, 0 < A i j) (k : ℕ) :
    solve A k ∈ Set.Icc (0 : Scales n) ((fun _ => radius A), (fun _ => 1)) := by
  suffices ∀ g : Grid n k, point A k g ∈ Set.Icc (0 : Scales n)
      ((fun _ => radius A), (fun _ => 1)) from this _
  intro g
  have hr := (rad h).1.le
  exact ⟨⟨fun i => mul_nonneg hr (gridUnit (g.1 i)).1, fun j => (gridUnit (g.2 j)).1⟩,
    ⟨fun i => mul_le_of_le_one_right hr (gridUnit (g.1 i)).2, fun j => (gridUnit (g.2 j)).2⟩⟩

private lemma upperLimit (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (p : Scales n) :
    Tendsto (fun k : ℕ => loss A p + errorConstant A / (k+1 : ℝ)) atTop (𝓝 (loss A p)) := by
  simpa only [mul_one_div, mul_zero, add_zero] using
    (tendsto_const_nhds (x := loss A p) (f := (atTop : Filter ℕ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul (errorConstant A))

end
end OMA.S_mo_168714_c2

open OMA.S_mo_168714_c2

theorem OMA.solution : type_of% @OMA.S_mo_168714_c2.main := by
  intro n A h
  refine ⟨estimate h, fun p => ⟨fun hp k => hp _, fun hp q => ?_⟩, ?_⟩
  · exact ge_of_tendsto (upperLimit A q)
      (Eventually.of_forall fun k => (hp k).trans (estimate h k q))
  obtain ⟨p, _, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq (bounded h)
  refine ⟨p, φ, hφ, ht, fun q => ?_⟩
  have hc : Continuous (loss A) := by unfold loss; fun_prop
  exact le_of_tendsto_of_tendsto ((hc.tendsto p).comp ht)
    ((upperLimit A q).comp hφ.tendsto_atTop)
    (Eventually.of_forall fun k => estimate h (φ k) q)
