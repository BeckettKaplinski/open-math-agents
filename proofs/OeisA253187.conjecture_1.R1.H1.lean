import OMAReductions.R_OeisA253187_conjecture_1_R1

open OeisA253187

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R1.H1 := by
  have h : ∀ n ≤ 150, ∃ x ≤ 10, ∃ y ≤ 10, x ≤ n ∧ y ≤ n ∧
      let s := Nat.polygonalNumber 5 x + Nat.generalizedPolygonalNumber 5 (-(y : ℤ))
      0 < if s ≤ n then countGeneralizedDecagonalIndex (n - s) else 0 := by decide +kernel
  intro n hn
  obtain ⟨x, _, y, _, hx, hy, e⟩ := h n hn
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  refine ⟨x, Finset.mem_range.mpr (by omega), ?_⟩
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_range.mpr (by omega), e⟩
