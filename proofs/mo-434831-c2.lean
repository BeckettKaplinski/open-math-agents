import OMAStatements.S_mo_434831_c2

namespace OMA.S_mo_434831_c2

noncomputable section

open Set

/- 单位立方体内，以 0 为锥顶，第一坐标为 1 的正方形为底。 -/
def wedge : Set Point :=
  {x | ∀ j, 0 ≤ x j ∧ x j ≤ 1 ∧ x j ≤ x 0}

lemma wedge_convex : Convex ℝ wedge := by
  intro x hx y hy a b ha hb hab j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨add_nonneg (mul_nonneg ha (hx j).1) (mul_nonneg hb (hy j).1), ?_, ?_⟩
  · calc
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hx j).2.1 ha)
        (mul_le_mul_of_nonneg_left (hy j).2.1 hb)
      _ = 1 := by simpa using hab
  · exact add_le_add (mul_le_mul_of_nonneg_left (hx j).2.2 ha)
      (mul_le_mul_of_nonneg_left (hy j).2.2 hb)

lemma wedge_solid : solid (model 1 1) = wedge := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ wedge_convex
    rintro _ ⟨i, rfl⟩ j
    fin_cases i <;> fin_cases j <;> norm_num [model]
  intro x hx
  let m := min (x 1) (x 2)
  let w : Fin 5 → ℝ := ![1 - x 0, x 0 - x 1 - x 2 + m, x 1 - m, m, x 2 - m]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact sub_nonneg.mpr (hx 0).2.1
    · change 0 ≤ x 0 - x 1 - x 2 + min (x 1) (x 2)
      rcases le_total (x 1) (x 2) with h | h
      · rw [min_eq_left h]
        linarith [(hx 2).2.2]
      · rw [min_eq_right h]
        linarith [(hx 1).2.2]
    · exact sub_nonneg.mpr (min_le_left _ _)
    · exact le_min (hx 1).1 (hx 2).1
    · exact sub_nonneg.mpr (min_le_right _ _)
  have hs : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_succ]; ring
  have he : ∑ i, w i • model 1 1 i = x := by
    funext j
    fin_cases j <;> simp [w, model, Fin.sum_univ_succ]
    ring
  rw [← he]
  exact (convex_convexHull ℝ _).sum_mem hw hs
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))

/- 沿体对角线伸缩。此变换与坐标置换交换。 -/
def stretch (t : ℝ) : Point →ₗ[ℝ] Point where
  toFun x j := x j + t * ∑ k, x k
  map_add' x y := by
    funext j
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

lemma stretch_apply (t : ℝ) (x : Point) (j : Fin 3) :
    stretch t x j = x j + t * ∑ k, x k := rfl

abbrev Param := Set.Ioi (1 : ℝ)

lemma stretch_inj (t : Param) : Function.Injective (stretch t) := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have hsum : (1 + 3 * (t : ℝ)) * ((∑ j, x j) - ∑ j, y j) = 0 := by
    simp only [stretch_apply, Fin.sum_univ_three] at h0 h1 h2 ⊢
    linear_combination h0 + h1 + h2
  have ht : 1 < (t : ℝ) := t.property
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left (by linarith))
  funext j
  have hj := congrFun h j
  simp only [stretch_apply, hs, add_left_inj] at hj
  exact hj

def family (t : Param) : Vertices := stretch t ∘ model 1 1

lemma family_pyramid (t : Param) : IsPyramid (family t) := by
  refine ⟨0, LinearEquiv.ofInjectiveEndo (stretch t) (stretch_inj t), 1, 1,
    zero_lt_one, zero_lt_one, by norm_num, ?_⟩
  funext i
  rw [zero_add]
  rfl

lemma family_solid (t : Param) : solid (family t) = stretch t '' wedge := by
  unfold family solid
  rw [Set.range_comp, ← LinearMap.image_convexHull]
  exact congrArg (fun S => (stretch t) '' S) wedge_solid

/- 每个整数立方体分成三块，分别以三个远面为底。 -/
abbrev Grid := Fin 3 → ℤ

def anchor (z : Grid) : Point := fun j => z j

def region (z : Grid) (i : Fin 3) : Set Point :=
  {x | ∀ j, 0 ≤ x j - z j ∧ x j - z j ≤ 1 ∧ x j - z j ≤ x i - z i}

def place (v : Point) (i : Fin 3) (x : Point) : Point :=
  fun j => v j + x (Equiv.swap 0 i j)

lemma place_bij (v : Point) (i : Fin 3) : Function.Bijective (place v i) := by
  constructor
  · intro x y h
    funext j
    simpa [place] using congrFun h (Equiv.swap 0 i j)
  · intro y
    refine ⟨fun j => (y - v) (Equiv.swap 0 i j), ?_⟩
    funext j
    simp [place]

lemma place_dist (v : Point) (i : Fin 3) (x y : Point) :
    distSq (place v i x) (place v i y) = distSq x y := by
  unfold distSq
  simp only [place, add_sub_add_left_eq_sub]
  exact Equiv.sum_comp (Equiv.swap 0 i) (fun j => (x j - y j) ^ 2)

lemma place_wedge (z : Grid) (i : Fin 3) :
    place (anchor z) i '' wedge = region z i := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    simpa [place, anchor] using hy (Equiv.swap 0 i j)
  · intro hx
    refine ⟨fun j => (x - anchor z) (Equiv.swap 0 i j), ?_, ?_⟩
    · intro j
      simpa [anchor] using hx (Equiv.swap 0 i j)
    · funext j
      simp [place]

lemma place_family (t : Param) (z : Grid) (i : Fin 3) :
    place (stretch t (anchor z)) i '' solid (family t) = stretch t '' region z i := by
  rw [family_solid, ← place_wedge, Set.image_image, Set.image_image]
  have he : ∀ x, place (stretch t (anchor z)) i (stretch t x) =
      stretch t (place (anchor z) i x) := by
    intro x
    funext j
    simp only [place, stretch_apply, Finset.sum_add_distrib, Equiv.sum_comp (Equiv.swap 0 i) x]
    ring
  simp only [he]

lemma cover_regions (x : Point) : ∃ z i, x ∈ region z i := by
  let z : Grid := fun j => ⌊x j⌋
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => x j - (z j : ℝ)) Finset.univ_nonempty
  refine ⟨z, i, fun j => ⟨sub_nonneg.mpr (Int.floor_le _), ?_, hi j (Finset.mem_univ _)⟩⟩
  exact (Int.fract_lt_one (x j)).le

/- 内点沿任意坐标轴向负方向稍移后仍在原集合中。 -/
lemma decrease {S : Set Point} {x : Point} (hx : x ∈ interior S) (j : Fin 3) :
    ∃ y ∈ S, y j < x j ∧ ∀ k, k ≠ j → y k = x k := by
  let f : ℝ → Point := fun r k => if k = j then r else x k
  have hc : Continuous f := by
    apply continuous_pi
    intro k
    by_cases h : k = j
    · simp only [f, h, if_true]
      exact continuous_id
    · simp [f, h, continuous_const]
  have he : f (x j) = x := by
    funext k
    by_cases h : k = j <;> simp [f, h]
  have hn : S ∈ nhds (f (x j)) := by
    rw [he]
    exact mem_interior_iff_mem_nhds.mp hx
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds hn)
  refine ⟨f (x j - ε / 2), hb ?_, ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · simp only [f, if_true]
    linarith
  · intro k hk
    simp [f, hk]

lemma interior_anchor {x : Point} {z : Grid} {i : Fin 3}
    (hx : x ∈ interior (region z i)) (j : Fin 3) : ⌈x j⌉ = z j + 1 := by
  obtain ⟨y, hy, hj, _⟩ := decrease hx j
  rw [Int.ceil_eq_iff]
  push_cast
  constructor <;> linarith [(hy j).1, (interior_subset hx j).2.1]

lemma interior_max {x : Point} {z : Grid} {i j : Fin 3}
    (hx : x ∈ interior (region z i)) (hne : j ≠ i) :
    x j - z j < x i - z i := by
  obtain ⟨y, hy, hi, hj⟩ := decrease hx i
  have h := (hy j).2.2
  rw [hj j hne] at h
  exact h.trans_lt (sub_lt_sub_right hi _)

lemma region_disjoint (z w : Grid) (i j : Fin 3) (h : (z, i) ≠ (w, j)) :
    Disjoint (interior (region z i)) (interior (region w j)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hzw : z = w := by
    funext k
    exact add_right_cancel ((interior_anchor hx k).symm.trans (interior_anchor hy k))
  subst w
  have hji : j ≠ i := by
    intro he
    exact h (by rw [he])
  exact (interior_max hx hji).not_ge (interior_subset hy i).2.2

lemma family_tiles (t : Param) : Tiles (solid (family t)) := by
  refine ⟨Grid × Fin 3, inferInstance, fun a => place (stretch t (anchor a.1)) a.2,
    fun a => ⟨place_bij _ _, place_dist _ _⟩, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := LinearMap.injective_iff_surjective.mp (stretch_inj t) y
    obtain ⟨z, i, hx⟩ := cover_regions x
    refine ⟨(z, i), ?_⟩
    rw [place_family]
    exact Set.mem_image_of_mem _ hx
  · rintro ⟨z, i⟩ ⟨w, j⟩ h
    rw [place_family, place_family]
    let e := (LinearEquiv.ofInjectiveEndo (stretch t) (stretch_inj t)).toContinuousLinearEquiv.toHomeomorph
    change Disjoint (interior (e '' region z i)) (interior (e '' region w j))
    rw [← e.image_interior, ← e.image_interior, Set.disjoint_image_iff e.injective]
    exact region_disjoint z w i j h

lemma upper_bound : Cardinal.mk tilingClasses ≤ Cardinal.mk ℝ := by
  have hs : tilingClasses ⊆ Set.range similarityClass := by
    rintro _ ⟨p, _, _, rfl⟩
    exact Set.mem_range_self p
  calc
    _ ≤ Cardinal.mk (Set.range similarityClass) := Cardinal.mk_le_mk_of_subset hs
    _ ≤ Cardinal.mk Vertices := Cardinal.mk_range_le
    _ = Cardinal.mk ℝ := by
      unfold Vertices Point
      simp only [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_fin, Cardinal.mk_real,
        Cardinal.power_natCast]
      rw [Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (by decide : 1 ≤ 3),
        Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (by decide : 1 ≤ 5)]

/- 五个顶点中，最短距离的平方恒为 2，最长距离的平方随参数严格增加。
即使允许任意重排，也能从长短之比恢复参数。 -/
def longestSq (t : Param) : ℝ := 3 * (1 + 3 * (t : ℝ)) ^ 2

lemma short_pair (t : Param) : distSq (family t 2) (family t 4) = 2 := by
  simp [family, distSq, Fin.sum_univ_three, stretch_apply, model]
  ring

lemma long_pair (t : Param) : distSq (family t 0) (family t 3) = longestSq t := by
  simp [family, distSq, Fin.sum_univ_three, stretch_apply, model, longestSq]
  ring

set_option maxHeartbeats 2000000 in
lemma pair_bounds (t : Param) (i j : Fin 5) (hne : i ≠ j) :
    2 ≤ distSq (family t i) (family t j) ∧
      distSq (family t i) (family t j) ≤ longestSq t := by
  have ht : 1 < (t : ℝ) := t.property
  have last (a b c : ℝ) : (![a,b,c] : Point) 2 = c := rfl
  fin_cases i <;> fin_cases j <;> try exact (hne rfl).elim
  all_goals
    constructor <;>
      norm_num [family, distSq, Fin.sum_univ_three, stretch_apply, model, longestSq, last] <;>
      nlinarith [sq_nonneg (t : ℝ)]

lemma class_self (p : Vertices) : p ∈ similarityClass p := by
  exact ⟨1, zero_lt_one, Equiv.refl _, fun i j => (one_mul _).symm⟩

lemma class_le (s t : Param) (h : similarityClass (family s) = similarityClass (family t)) :
    longestSq s ≤ longestSq t := by
  have hmem : family t ∈ similarityClass (family s) := h.symm ▸ class_self (family t)
  obtain ⟨c, _, σ, he⟩ := hmem
  have hmin := (pair_bounds t (σ 2) (σ 4) (σ.injective.ne (by decide))).1
  have hmax := (pair_bounds t (σ 0) (σ 3) (σ.injective.ne (by decide))).2
  rw [he, short_pair] at hmin
  rw [he, long_pair] at hmax
  have hc : 1 ≤ c := by linarith
  exact (le_mul_of_one_le_left (show 0 ≤ longestSq s by unfold longestSq; positivity) hc).trans hmax

lemma distinct_classes :
    Function.Injective (fun t : Param => similarityClass (family t)) := by
  intro s t h
  have he := le_antisymm (class_le s t h) (class_le t s h.symm)
  have hs : 1 < (s : ℝ) := s.property
  have ht : 1 < (t : ℝ) := t.property
  apply Subtype.ext
  have hz : ((s : ℝ) - (t : ℝ)) * (2 + 3 * ((s : ℝ) + (t : ℝ))) = 0 := by
    unfold longestSq at he
    linear_combination he / 9
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by linarith))

lemma lower_bound : Cardinal.mk ℝ ≤ Cardinal.mk tilingClasses := by
  let F : Param → tilingClasses := fun t =>
    ⟨similarityClass (family t), family t, family_pyramid t, family_tiles t, rfl⟩
  have hf : Function.Injective F := by
    intro s t h
    exact distinct_classes (congrArg Subtype.val h)
  rw [Cardinal.mk_real, ← Cardinal.mk_Ioi_real 1]
  exact Cardinal.mk_le_of_injective hf

end
end OMA.S_mo_434831_c2

open OMA.S_mo_434831_c2

theorem OMA.solution : type_of% @OMA.S_mo_434831_c2.main :=
  le_antisymm upper_bound lower_bound
