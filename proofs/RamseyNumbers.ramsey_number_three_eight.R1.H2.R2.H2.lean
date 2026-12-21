import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2

open Finset SimpleGraph

theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_three_eight_R1_H2_R2.H2 := by
  classical
  intro V _ _ G tri T A ia dis three
  obtain ⟨B, sub, card⟩ := exists_subset_card_eq three
  obtain ⟨⟨x, bx⟩, ⟨y, by'⟩, ne, e⟩ := G.not_isClique_iff.mp
    (show ¬ G.IsClique ↑B from fun h => tri B ⟨h, card⟩)
  obtain ⟨xt, xa, nx⟩ := (mem_filter.mp (sub bx)).2
  obtain ⟨yt, ya, ny⟩ := (mem_filter.mp (sub by')).2
  have hxy : x ≠ y := fun h => ne (Subtype.ext h)
  refine ⟨insert x (insert y A), ⟨?_, by simp [hxy, xa, ya]⟩,
    by simp [disjoint_insert_left, xt, yt, dis]⟩
  rw [coe_insert, coe_insert, isClique_insert, isClique_insert]
  refine ⟨⟨ia, fun a ha h => ⟨h, ny a ha⟩⟩, ?_⟩
  rintro a (rfl | ha) h
  · exact ⟨h, e⟩
  · exact ⟨h, nx a ha⟩
