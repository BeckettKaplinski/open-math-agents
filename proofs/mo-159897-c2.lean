import OMAStatements.S_mo_159897_c2

open OMA.S_mo_159897_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159897_c2.main) := by
  intro h
  let p : Fin 1 → ℝ := fun _ => 1
  obtain ⟨U, hu⟩ := h 1 {p} p isClosed_singleton (convex_singleton p)
    (by simp [p]) rfl (by simp [p]) (by simp)
  obtain ⟨_, _, hi, _, hmax⟩ := hu.2.2 1 one_pos
  have hsub : U 1 ⊆ {((1 : ℝ) + 1) • p} := by
    rw [← hmax]
    intro x hx
    exact ⟨hx, by simp [score, p]⟩
  have hempty := interior_mono hsub
  rw [interior_singleton] at hempty
  exact hi.ne_empty (Set.eq_empty_of_subset_empty hempty)
