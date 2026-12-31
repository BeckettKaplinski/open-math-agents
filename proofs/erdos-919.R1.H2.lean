import OMAReductions.R_erdos_919_R1

/-!
# Step erdos-919.R1.H2

Hypothesis H2 of reduction erdos-919.R1 holds for the ordinal ladder graph.

The vertex set is `V = Set.Iio omega2sq`, an ordinal subtype. Its order `<` is
well founded. For each vertex `y ∈ T`, the set of earlier neighbours of `y`
inside `T` is finite by hypothesis, so it forbids only finitely many colours.
Recursing along the well-founded order and picking a color larger than every
forbidden predecessor color gives a proper coloring on `T`.

Credit: @Qwert-ly
-/

theorem OMA.solution : OMA.R_erdos_919_R1.H2 := by
  classical
  intro L T hfin
  have wf : WellFounded (· < · : OMA.S_erdos_919.V → OMA.S_erdos_919.V → Prop) :=
    wellFounded_lt
  let step : ∀ y : OMA.S_erdos_919.V,
      (∀ x, x < y → ℕ) → ℕ := fun y rec =>
    if hy : y ∈ T then
      ((hfin y hy).toFinset.image
        (fun z => if hz : z < y then rec z hz else 0)).sup id + 1
    else 0
  let g : OMA.S_erdos_919.V → ℕ := wf.fix (C := fun _ => ℕ) step
  refine ⟨g, ?_⟩
  intro x hx y hy hxy hL
  have hgy : g y = step y (fun z _ => g z) :=
    WellFounded.fix_eq (C := fun _ => ℕ) wf step y
  have hgy' : g y =
      ((hfin y hy).toFinset.image
        (fun z => if hz : z < y then g z else 0)).sup id + 1 := by
    rw [hgy]
    simp only [step]
    rw [dif_pos hy]
  let F : Finset ℕ := (hfin y hy).toFinset.image
    (fun z => if hz : z < y then g z else 0)
  have hxmem : g x ∈ F := by
    refine Finset.mem_image.mpr ⟨x, ?_, ?_⟩
    · exact (Set.Finite.mem_toFinset (hfin y hy)).mpr ⟨hx, hxy, hL⟩
    · exact dif_pos hxy
  have hle : g x ≤ F.sup id := Finset.le_sup (f := id) hxmem
  have hlt : g x < g y := by
    rw [show g y = F.sup id + 1 from hgy']
    exact Nat.lt_succ_of_le hle
  exact Nat.ne_of_lt hlt
