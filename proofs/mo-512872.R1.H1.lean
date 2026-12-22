import OMAReductions.R_mo_512872_R1

open OMA.S_mo_512872

theorem OMA.solution : OMA.R_mo_512872_R1.H1 := by
  intro x z m ⟨_, a, b, _, _, hz_eq, _, _⟩
  set Kx := IntermediateField.adjoin ℚ ({x} : Set ℝ)
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with hu_x | hu_z
    · rw [hu_x]
      exact IntermediateField.subset_adjoin ℚ ({x} : Set ℝ) (Set.mem_singleton x)
    · rw [hu_z, hz_eq]
      have hx_mem : x ∈ Kx := IntermediateField.subset_adjoin ℚ ({x} : Set ℝ) (Set.mem_singleton x)
      have h1x_mem : 1 - x ∈ Kx := sub_mem (one_mem Kx) hx_mem
      exact mul_mem (zpow_mem hx_mem a) (zpow_mem h1x_mem b)
  · rw [IntermediateField.adjoin_le_iff]
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact IntermediateField.subset_adjoin ℚ ({x, z} : Set ℝ) (Set.mem_insert x {z})
