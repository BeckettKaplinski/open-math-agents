import OMAStatements.S_mo_332026_c2

open Set OMA.S_mo_332026_c2

private theorem vertex_mem (A : Vertices) (i : Fin 3) : A i ∈ triangle A :=
  subset_convexHull ℝ (range A) (mem_range_self i)

private theorem closed_all {X : Type} {I : Sort*} [TopologicalSpace X] {p : X → I → Prop}
    (h : ∀ i, IsClosed {x | p x i}) : IsClosed {x | ∀ i, p x i} := by
  rw [show {x | ∀ i, p x i} = ⋂ i, {x | p x i} by ext; simp]
  exact isClosed_iInter h

private theorem closed_side (a b : Plane) : IsClosed (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact (isCompact_Icc.image (lipschitzWith_lineMap (𝕜 := ℝ) a b).continuous).isClosed

private theorem assemble (A B : Vertices) (σ : Equiv.Perm (Fin 3)) (h : FiniteTest A B σ) :
    ∃ g : triangle A → triangle B,
      (∀ x i j, x.val ∈ segment ℝ (A i) (A j) →
        (g x).val ∈ segment ℝ (B (σ i)) (B (σ j))) ∧
      ∀ x y, dist (g x).val (g y).val ≤ dist x.val y.val := by
  classical
  let _ : CompactSpace (triangle B) :=
    isCompact_iff_compactSpace.mp ((finite_range B).isCompact_convexHull ℝ)
  let C (s : Finset (triangle A)) : Set (triangle A → triangle B) :=
    {g | (∀ x ∈ s, ∀ i j, x.val ∈ segment ℝ (A i) (A j) →
          (g x).val ∈ segment ℝ (B (σ i)) (B (σ j))) ∧
         ∀ x ∈ s, ∀ y ∈ s, dist (g x).val (g y).val ≤ dist x.val y.val}
  have hc (s) : IsClosed (C s) := by
    apply IsClosed.inter
    · refine closed_all fun x => closed_all fun _ => closed_all fun i =>
        closed_all fun j => closed_all fun _ => ?_
      exact (closed_side _ _).preimage (continuous_subtype_val.comp (continuous_apply x))
    · refine closed_all fun x => closed_all fun _ => closed_all fun y => closed_all fun _ => ?_
      exact isClosed_le ((continuous_subtype_val.comp (continuous_apply x)).dist
        (continuous_subtype_val.comp (continuous_apply y))) continuous_const
  have hn (s : Finset (triangle A)) : (C s).Nonempty := by
    let e := s.equivFin
    obtain ⟨y, hy, hs, hd⟩ := h s.card (fun k => (e.symm k).val.val)
      (fun k => (e.symm k).val.property)
    let g : triangle A → triangle B := fun x =>
      if hx : x ∈ s then ⟨y (e ⟨x, hx⟩), hy _⟩ else ⟨B 0, vertex_mem B 0⟩
    refine ⟨g, ?_, ?_⟩
    · intro x hx i j
      simpa [g, hx] using hs (e ⟨x, hx⟩) i j
    · intro x hx z hz
      simpa [g, hx, hz] using hd (e ⟨x, hx⟩) (e ⟨z, hz⟩)
  have hm : Antitone C := by
    intro s t hst g hg
    exact ⟨fun x hx => hg.1 x (hst hx), fun x hx y hy => hg.2 x (hst hx) y (hst hy)⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun s t => ⟨s ∪ t, hm Finset.subset_union_left, hm Finset.subset_union_right⟩)
    hn (fun s => (hc s).isCompact) hc
  replace hg := mem_iInter.mp hg
  exact ⟨g, fun x => (hg {x}).1 x (by simp),
    fun x y => (hg {x, y}).2 x (by simp) y (by simp)⟩

private theorem radial_unique {a b x y : Plane} (hx : x ∈ segment ℝ a b)
    (hy : y ∈ segment ℝ a b) (h : dist x a = dist y a) : x = y := by
  by_cases hab : a = b
  · subst b
    simp only [segment_same, mem_singleton_iff] at hx hy
    exact hx.trans hy.symm
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  rw [dist_lineMap_left, dist_lineMap_left, Real.norm_of_nonneg hu.1,
    Real.norm_of_nonneg hv.1] at h
  rw [mul_right_cancel₀ (dist_pos.mpr hab).ne' h]

private theorem onto_side {a b c d : Plane} {f : Plane → Plane}
    (hc : ContinuousOn f (segment ℝ a b)) (ha : f a = c) (hb : f b = d)
    (hm : MapsTo f (segment ℝ a b) (segment ℝ c d)) :
    f '' segment ℝ a b = segment ℝ c d := by
  refine Subset.antisymm hm.image_subset ?_
  intro y hy
  have hr : dist y c ∈ Icc (dist (f a) c) (dist (f b) c) := by
    rw [ha, hb, dist_self, dist_comm d c]
    exact ⟨dist_nonneg, segment_subset_closedBall_left c d hy⟩
  obtain ⟨x, hx, he⟩ := (convex_segment (𝕜 := ℝ) a b).isPreconnected.intermediate_value
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
    ((continuous_id.dist (continuous_const (y := c))).comp_continuousOn hc) hr
  exact ⟨x, hx, radial_unique (hm hx) hy he⟩

theorem OMA.solution : type_of% @OMA.S_mo_332026_c2.main := by
  classical
  intro A B
  constructor
  · rintro ⟨σ, f, hl, hm, _, hs⟩
    refine ⟨σ, ?_⟩
    intro n x hx
    refine ⟨fun k => f (x k), fun k => hm (hx k), ?_, ?_⟩
    · intro k i j hk
      rw [← hs i j]
      exact mem_image_of_mem f hk
    · intro k l
      simpa using lipschitzOnWith_iff_dist_le_mul.mp hl _ (hx k) _ (hx l)
  · rintro ⟨σ, h⟩
    obtain ⟨g, hs, hd⟩ := assemble A B σ h
    let f : Plane → Plane := fun x => if hx : x ∈ triangle A then (g ⟨x, hx⟩).val else B 0
    have hf (x) (hx : x ∈ triangle A) : f x = (g ⟨x, hx⟩).val := dif_pos hx
    have hl : LipschitzOnWith 1 f (triangle A) := by
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro x hx y hy
      rw [hf x hx, hf y hy]
      simpa using hd ⟨x, hx⟩ ⟨y, hy⟩
    have sub (i j) : segment ℝ (A i) (A j) ⊆ triangle A :=
      (convex_convexHull ℝ (range A)).segment_subset (vertex_mem A i) (vertex_mem A j)
    have hm (i j) : MapsTo f (segment ℝ (A i) (A j)) (segment ℝ (B (σ i)) (B (σ j))) := by
      intro x hx
      rw [hf x (sub i j hx)]
      exact hs _ i j hx
    have hv (i) : f (A i) = B (σ i) := by
      simpa only [segment_same, mem_singleton_iff] using hm i i (left_mem_segment ℝ _ _)
    refine ⟨σ, f, hl, ?_, hv, fun i j =>
      onto_side (hl.continuousOn.mono (sub i j)) (hv i) (hv j) (hm i j)⟩
    intro x hx
    rw [hf x hx]
    exact (g ⟨x, hx⟩).property
