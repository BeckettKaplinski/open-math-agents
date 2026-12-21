import OMAReductions.R_oeis_a306790_R1

-- Credit: @josusanmartin

theorem OMA.solution : OMA.R_oeis_a306790_R1.H1 := by
  have h : ∀ n ≤ (300 : ℕ), 0 < n →
      ∃ x ∈ Finset.Icc (-12 : ℤ) 12, ∃ y ≤ (7 : ℕ), ∃ z ≤ (11 : ℕ), x ≠ 0 ∧
        x * (3*x + 1) / 2 + (y : ℤ)*(y+1)*(y+2)/2 + (z : ℤ)*(z+1)*(z+2)/6 = n := by
    decide +kernel
  intro n a b
  obtain ⟨x, _, y, _, z, _, e⟩ := h n a b
  exact ⟨x, y, z, e⟩
