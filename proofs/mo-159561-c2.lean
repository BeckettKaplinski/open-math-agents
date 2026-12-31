import OMAStatements.S_mo_159561_c2

open OMA.S_mo_159561_c2

namespace CoordinateHull

variable {n : ℕ} {P : Set (Fin n → ℝ)}

/-- 立方体内的严格凸组合落在端面上时，两个端点都在该端面上。
因此先取凸包，再取端面上的点，不会超出原来两个截面的凸包。 -/
private lemma face_of_hull (i : Fin n) (hP : ∀ x ∈ P, 0 ≤ x i ∧ x i ≤ 1) :
    {x ∈ convexHull ℝ P | x i = 0 ∨ x i = 1} ⊆ faceHull i P := by
  let S : Set (Fin n → ℝ) := {x | (0 ≤ x i ∧ x i ≤ 1) ∧
    ((x i = 0 ∨ x i = 1) → x ∈ faceHull i P)}
  have sub : P ⊆ S := by
    intro x hx
    exact ⟨hP x hx, fun h => subset_convexHull ℝ _ ⟨hx, h⟩⟩
  have hc : Convex ℝ S := by
    apply convex_iff_forall_pos.mpr
    rintro x ⟨⟨hx0, hx1⟩, fx⟩ y ⟨⟨hy0, hy1⟩, fy⟩ a b ha hb hab
    have ax0 := mul_nonneg ha.le hx0
    have by0 := mul_nonneg hb.le hy0
    have ax1 := mul_le_of_le_one_right ha.le hx1
    have by1 := mul_le_of_le_one_right hb.le hy1
    change (0 ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ 1) ∧
      ((a * x i + b * y i = 0 ∨ a * x i + b * y i = 1) → a • x + b • y ∈ faceHull i P)
    refine ⟨⟨add_nonneg ax0 by0, (add_le_add ax1 by1).trans_eq hab⟩, ?_⟩
    have cv : Convex ℝ (faceHull i P) := convex_convexHull ℝ _
    rintro (h | h)
    · have ex : x i = 0 := (mul_eq_zero.mp (show a * x i = 0 by linarith)).resolve_left ha.ne'
      have ey : y i = 0 := (mul_eq_zero.mp (show b * y i = 0 by linarith)).resolve_left hb.ne'
      exact cv (fx (.inl ex)) (fy (.inl ey)) ha.le hb.le hab
    · have ex : x i = 1 := mul_left_cancel₀ ha.ne' (show a * x i = a * 1 by linarith)
      have ey : y i = 1 := mul_left_cancel₀ hb.ne' (show b * y i = b * 1 by linarith)
      exact cv (fx (.inr ex)) (fy (.inr ey)) ha.le hb.le hab
  rintro x ⟨hx, hi⟩
  exact (convexHull_min sub hc hx).2 hi

/-- 归纳中只要求已经处理过的坐标取二元值。 -/
private lemma sweep_subset (cube : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (order : List (Fin n)) :
    sweep P order ⊆ convexHull ℝ {x ∈ P | ∀ i ∈ order, x i = 0 ∨ x i = 1} := by
  induction order with
  | nil =>
    intro x hx
    exact subset_convexHull ℝ _ ⟨hx, by simp⟩
  | cons i rest ih =>
    let T := {x ∈ P | ∀ j ∈ rest, x j = 0 ∨ x j = 1}
    change faceHull i (sweep P rest) ⊆ _
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro x ⟨hx, hi⟩
    have hT : x ∈ faceHull i T :=
      face_of_hull (P := T) i (fun y hy => cube y hy.1 i) ⟨ih hx, hi⟩
    refine convexHull_mono ?_ hT
    rintro y ⟨⟨hy, hr⟩, yi⟩
    refine ⟨hy, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact yi
    · exact hr j hj

private lemma survives {x : Fin n → ℝ} (hx : x ∈ P) (h : ∀ i, x i = 0 ∨ x i = 1)
    (order : List (Fin n)) : x ∈ sweep P order := by
  induction order with
  | nil => exact hx
  | cons i rest ih =>
    change x ∈ faceHull i (sweep P rest)
    exact subset_convexHull ℝ _ ⟨ih, h i⟩

private lemma exact_hull (cube : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hn : Nonempty (Fin n)) (order : List (Fin n)) (cover : ∀ i, i ∈ order) :
    sweep P order = convexHull ℝ {x ∈ P | ∃ z : Fin n → ℤ, (fun j => (z j : ℝ)) = x} := by
  apply Set.Subset.antisymm
  · refine (sweep_subset cube order).trans (convexHull_mono ?_)
    rintro x ⟨hx, bits⟩
    refine ⟨hx, fun j => if x j = 0 then 0 else 1, ?_⟩
    funext j
    rcases bits j (cover j) with h | h <;> simp [h]
  · have hc : Convex ℝ (sweep P order) := by
      cases order with
      | nil =>
        obtain ⟨i⟩ := hn
        exact (List.not_mem_nil (cover i)).elim
      | cons i rest => exact convex_convexHull ℝ _
    apply convexHull_min _ hc
    rintro x ⟨hx, z, rfl⟩
    apply survives hx _ order
    intro i
    have hz : 0 ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ 1 := cube _ hx i
    have hz' : 0 ≤ z i ∧ z i ≤ 1 := by exact_mod_cast hz
    have bit : z i = 0 ∨ z i = 1 := by omega
    exact_mod_cast bit

private lemma criterion (cube : ∀ x ∈ P, ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hn : Nonempty (Fin n)) (order : List (Fin n)) (cover : ∀ i, i ∈ order) :
    (sweep P order).Nonempty ↔ ∃ z : Fin n → ℤ, (fun j => (z j : ℝ)) ∈ P := by
  rw [exact_hull cube hn order cover, convexHull_nonempty_iff]
  constructor
  · rintro ⟨x, hx, z, rfl⟩
    exact ⟨z, hx⟩
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, z, rfl⟩

private lemma stable_sweep (h : ∀ i, faceHull i P = P) (order : List (Fin n)) :
    sweep P order = P := by
  induction order with
  | nil => rfl
  | cons i rest ih =>
    change faceHull i (sweep P rest) = P
    rw [ih, h i]

end CoordinateHull

namespace InteriorBox

/-- 前 n 行给出 3 xᵢ ≥ 1，后 n 行给出 -3 xᵢ ≥ -2。 -/
private def boxA (n : ℕ) : Rows (n + n) n := fun i j =>
  match (finSumFinEquiv (m := n) (n := n)).symm i with
  | .inl k => if k = j then 3 else 0
  | .inr k => if k = j then -3 else 0

private def boxB (n : ℕ) (i : Fin (n + n)) : ℝ :=
  match (finSumFinEquiv (m := n) (n := n)).symm i with
  | .inl _ => 1
  | .inr _ => -2

private lemma box_spec {n : ℕ} (x : Fin n → ℝ) :
    x ∈ feasible (boxA n) (boxB n) ↔ ∀ j, 1 ≤ 3 * x j ∧ 3 * x j ≤ 2 := by
  constructor
  · intro hx j
    have hl := hx (finSumFinEquiv (m := n) (n := n) (.inl j))
    have hu := hx (finSumFinEquiv (m := n) (n := n) (.inr j))
    simp only [boxA, boxB, Equiv.symm_apply_apply] at hl hu
    simp [ite_mul] at hl hu
    exact ⟨hl, by linarith⟩
  · intro hx i
    obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := n) (n := n)).surjective i
    simp only [boxA, boxB, Equiv.symm_apply_apply]
    cases s with
    | inl j => simpa [ite_mul] using (hx j).1
    | inr j =>
      simp [ite_mul]
      linarith [(hx j).2]

private lemma box_not_tu {n : ℕ} (hn : 0 < n) : ¬ (boxA n).IsTotallyUnimodular := by
  intro h
  let j : Fin n := ⟨0, hn⟩
  obtain ⟨s, hs⟩ := h.apply (Fin.castAdd n j) j
  cases s <;> norm_num [boxA] at hs

private lemma box_no_integer {n : ℕ} (hn : 0 < n) :
    ¬ ∃ z : Fin n → ℤ, (fun j => (z j : ℝ)) ∈ feasible (boxA n) (boxB n) := by
  rintro ⟨z, hz⟩
  let j : Fin n := ⟨0, hn⟩
  have h : 1 ≤ 3 * (z j : ℝ) ∧ 3 * (z j : ℝ) ≤ 2 := (box_spec _).mp hz j
  have hi : 1 ≤ 3 * z j ∧ 3 * z j ≤ 2 := by exact_mod_cast h
  omega

end InteriorBox

open CoordinateHull InteriorBox

theorem OMA.solution : type_of% @OMA.S_mo_159561_c2.main := by
  constructor
  · intro m n A b hne cube hA
    have hn : Nonempty (Fin n) := by
      by_contra h
      let _ : IsEmpty (Fin n) := not_nonempty_iff.mp h
      exact hA (Matrix.emptyCols_isTotallyUnimodular A)
    constructor
    · intro order cover
      exact ⟨exact_hull cube hn order cover, criterion cube hn order cover⟩
    · intro stable
      apply (criterion cube hn (List.finRange n) (by simp)).mp
      rwa [stable_sweep stable]
  · intro n hn
    refine ⟨n + n, boxA n, boxB n, ?_, ?_, box_not_tu hn, box_no_integer hn⟩
    · refine ⟨fun _ => 1 / 2, (box_spec _).mpr ?_⟩
      intro j
      norm_num
    · intro x hx j
      obtain ⟨hl, hu⟩ := (box_spec _).mp hx j
      constructor <;> linarith
