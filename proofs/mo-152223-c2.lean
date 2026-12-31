import OMAStatements.S_mo_152223_c2

open Set Topology
namespace OMA.S_mo_152223_c2
noncomputable section

private abbrev square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

private theorem square_disk : Nonempty (square ≃ₜ Disk) := by
  let e := Complex.equivRealProdCLM.symm.toHomeomorph
  have hc : IsCompact (e '' square) := (isCompact_Icc.prod isCompact_Icc).image e.continuous
  have hv : Convex ℝ (e '' square) :=
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).linear_image
      Complex.equivRealProdCLM.symm.toLinearEquiv.toLinearMap
  have hi : (interior (e '' square)).Nonempty := by
    rw [← e.image_interior, show square = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 from rfl,
      interior_prod_eq, interior_Icc]
    exact ((nonempty_Ioo.mpr zero_lt_one).prod (nonempty_Ioo.mpr zero_lt_one)).image _
  obtain ⟨h, _, he, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hv hi hc.isBounded
  rw [hc.isClosed.closure_eq] at he
  exact ⟨((e.image square).trans (h.image _)).trans (Homeomorph.setCongr he)⟩

variable {X : Type} [TopologicalSpace X]

namespace Cuts
variable (C : Cuts X)

private def levels (x : X) : Set ℝ := (fun q : ℚ => (q : ℝ)) '' {q | x ∈ C.upper q}

private def coord (x : X) := sSup (C.levels x)

private theorem levels_ne (x : X) : (C.levels x).Nonempty :=
  ⟨_, -1, C.below _ (by norm_num) x, rfl⟩

private theorem bound {x : X} {p : ℚ} (h : x ∈ C.lower p) :
    (p : ℝ) ∈ upperBounds (C.levels x) := by
  rintro _ ⟨q, hq, rfl⟩
  suffices q ≤ p by exact Rat.cast_le.mpr this
  by_contra! hp
  rcases C.cover p q hp x with h' | h'
  · exact C.apart p x h h'
  · exact C.apart q x h' hq

private theorem le_coord {x : X} {p : ℚ} (h : x ∈ C.upper p) : (p : ℝ) ≤ C.coord x :=
  le_csSup ⟨_, C.bound (C.above 2 (by norm_num) x)⟩ ⟨p, h, rfl⟩

private theorem coord_le {x : X} {p : ℚ} (h : x ∈ C.lower p) : C.coord x ≤ (p : ℝ) :=
  csSup_le (C.levels_ne x) (C.bound h)

private theorem upper_of_lt {x : X} {p : ℚ} (h : (p : ℝ) < C.coord x) : x ∈ C.upper p := by
  obtain ⟨q, hp, hq⟩ := exists_rat_btwn h
  exact (C.cover p q (by exact_mod_cast hp) x).resolve_right fun hl => hq.not_ge (C.coord_le hl)

private theorem lower_of_lt {x : X} {q : ℚ} (h : C.coord x < (q : ℝ)) : x ∈ C.lower q := by
  obtain ⟨p, hp, hq⟩ := exists_rat_btwn h
  exact (C.cover p q (by exact_mod_cast hq) x).resolve_left fun hu => hp.not_ge (C.le_coord hu)

private theorem coord_mem (x : X) : C.coord x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · by_contra! h
    obtain ⟨p, hp, h0⟩ := exists_rat_btwn h
    exact hp.not_ge (C.le_coord (C.below p (by exact_mod_cast h0) x))
  · by_contra! h
    obtain ⟨q, h1, hq⟩ := exists_rat_btwn h
    exact hq.not_ge (C.coord_le (C.above q (by exact_mod_cast h1) x))

private theorem coord_cont : Continuous C.coord := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨p, hp, h⟩ := exists_rat_btwn ha
    filter_upwards [(C.open_upper p).mem_nhds (C.upper_of_lt h)] with y hy
    exact hp.trans_le (C.le_coord hy)
  · intro b hb
    obtain ⟨q, h, hq⟩ := exists_rat_btwn hb
    filter_upwards [(C.open_lower q).mem_nhds (C.lower_of_lt h)] with y hy
    exact (C.coord_le hy).trans_lt hq

private theorem coord_wall {x : X} {p : ℚ} (hx : x ∈ C.wall p) : C.coord x = (p : ℝ) := by
  exact le_antisymm (le_of_not_gt fun h => hx (.inr (C.upper_of_lt h)))
    (le_of_not_gt fun h => hx (.inl (C.lower_of_lt h)))

private theorem coord_lt {x y : X} (h : C.separates x y) : C.coord x < C.coord y := by
  obtain ⟨p, q, hpq, hx, hy⟩ := h
  exact (C.coord_le hx).trans_lt ((Rat.cast_lt.mpr hpq).trans_le (C.le_coord hy))

end Cuts

private def slices (f : X → ℝ) (hf : Continuous f) (hr : ∀ x, f x ∈ Icc (0 : ℝ) 1) :
    Cuts X where
  lower q := {x | f x < (q : ℝ)}
  upper p := {x | (p : ℝ) < f x}
  open_lower _ := isOpen_lt hf continuous_const
  open_upper _ := isOpen_lt continuous_const hf
  apart q x h k := lt_asymm (show f x < (q : ℝ) from h) (show (q : ℝ) < f x from k)
  cover p q h x := (lt_or_ge (p : ℝ) (f x)).imp_right fun hx =>
    hx.trans_lt (Rat.cast_lt.mpr h)
  below p h x := lt_of_lt_of_le (by exact_mod_cast h : (p : ℝ) < 0) (hr x).1
  above q h x := lt_of_le_of_lt (hr x).2 (by exact_mod_cast h : (1 : ℝ) < q)

private theorem slices_sep {f : X → ℝ} {hf hr} {x y : X} (h : f x < f y) :
    (slices f hf hr).separates x y := by
  obtain ⟨p, hx, hp⟩ := exists_rat_btwn h
  obtain ⟨q, hpq, hy⟩ := exists_rat_btwn hp
  exact ⟨p, q, by exact_mod_cast hpq, hx, hy⟩

private theorem slices_wall {f : X → ℝ} {hf hr} {x : X} {p : ℚ} (h : f x = ↑p) :
    x ∈ (slices f hf hr).wall p := by
  change ¬ (f x < (p : ℝ) ∨ (p : ℝ) < f x)
  simp [h]

private theorem rat_mem {p : ℚ} : (p : ℝ) ∈ Icc (0 : ℝ) 1 ↔ p ∈ Icc (0 : ℚ) 1 := by
  simp only [mem_Icc]
  norm_cast

private theorem fills_square [CompactSpace X] (A B : Cuts X)
    (cross : ∀ p q : ℚ, p ∈ Icc 0 1 → q ∈ Icc 0 1 → (A.wall p ∩ B.wall q).Nonempty) :
    square ⊆ range (fun x => (A.coord x, B.coord x)) := by
  let D := Ioo (0 : ℝ) 1 ∩ range (fun q : ℚ => (q : ℝ))
  have hd : Icc (0 : ℝ) 1 ⊆ closure D := by
    rw [← closure_Ioo zero_ne_one]
    apply closure_minimal _ isClosed_closure
    intro x hx
    exact isOpen_Ioo.inter_closure ⟨hx, Rat.denseRange_cast x⟩
  have hs : square ⊆ closure (D ×ˢ D) := by
    rw [closure_prod_eq]
    exact fun _ h => ⟨hd h.1, hd h.2⟩
  refine hs.trans (closure_minimal ?_
    (isCompact_range (A.coord_cont.prodMk B.coord_cont)).isClosed)
  rintro ⟨u,v⟩ ⟨⟨hu,p,hp⟩,⟨hv,q,hq⟩⟩
  change (p : ℝ) = u at hp
  change (q : ℝ) = v at hq
  subst u v
  change (p : ℝ) ∈ Ioo (0 : ℝ) 1 at hu
  change (q : ℝ) ∈ Ioo (0 : ℝ) 1 at hv
  obtain ⟨x, hx, hy⟩ := cross p q
    ⟨by exact_mod_cast hu.1.le, by exact_mod_cast hu.2.le⟩
    ⟨by exact_mod_cast hv.1.le, by exact_mod_cast hv.2.le⟩
  exact ⟨x, Prod.ext (A.coord_wall hx) (B.coord_wall hy)⟩

end
end OMA.S_mo_152223_c2

open OMA.S_mo_152223_c2

theorem OMA.solution : type_of% @OMA.S_mo_152223_c2.main := by
  intro X t
  obtain ⟨d⟩ := square_disk
  constructor
  · rintro ⟨h⟩
    let e := h.trans d.symm
    let f : X → ℝ := fun x => (e x).val.1
    let g : X → ℝ := fun x => (e x).val.2
    have he := continuous_subtype_val.comp e.continuous
    refine ⟨h.symm.compactSpace, slices f he.fst (fun x => (e x).property.1),
      slices g he.snd (fun x => (e x).property.2), ?_, ?_⟩
    · intro x y hxy
      rcases lt_trichotomy (f x) (f y) with hf | hf | hf
      · exact .inl (slices_sep hf)
      · right
        right
        rcases lt_trichotomy (g x) (g y) with hg | hg | hg
        · exact .inl (slices_sep hg)
        · exact False.elim (hxy (e.injective (Subtype.ext (Prod.ext hf hg))))
        · exact .inr (slices_sep hg)
      · exact .inr (.inl (slices_sep hf))
    · intro p q hp hq
      let z : square := ⟨(p,q), rat_mem.mpr hp, rat_mem.mpr hq⟩
      obtain ⟨x, hx⟩ := e.surjective z
      exact ⟨x, slices_wall (congrArg (fun a : square => a.val.1) hx),
        slices_wall (congrArg (fun a : square => a.val.2) hx)⟩
  · rintro ⟨hc, A, B, sep, cross⟩
    let F : X → square := fun x => ⟨(A.coord x, B.coord x), A.coord_mem x, B.coord_mem x⟩
    have hF : Continuous F := (A.coord_cont.prodMk B.coord_cont).subtype_mk _
    have hi : Function.Injective F := by
      intro x y he
      have ha : A.coord x = A.coord y := congrArg (fun z : square => z.val.1) he
      have hb : B.coord x = B.coord y := congrArg (fun z : square => z.val.2) he
      by_contra h
      rcases sep x y h with h' | h' | h' | h'
      · exact (A.coord_lt h').ne ha
      · exact (A.coord_lt h').ne ha.symm
      · exact (B.coord_lt h').ne hb
      · exact (B.coord_lt h').ne hb.symm
    have hs : Function.Surjective F := by
      intro z
      obtain ⟨x, hx⟩ := fills_square A B cross z.property
      exact ⟨x, Subtype.ext hx⟩
    exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hi, hs⟩) hF).trans d⟩
