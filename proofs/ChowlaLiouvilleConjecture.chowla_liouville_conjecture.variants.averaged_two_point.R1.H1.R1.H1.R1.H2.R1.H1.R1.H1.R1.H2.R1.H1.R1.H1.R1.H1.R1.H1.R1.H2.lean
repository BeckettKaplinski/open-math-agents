import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @bigdegenenergy

open Finset

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c hc0 hc2 K
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp
  · have hsub : (Finset.Icc 1 K).filter Nat.Prime ⊆
        insert K ((Finset.Icc 1 (K - 1)).filter Nat.Prime) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      by_cases hpK : p = K
      · exact Or.inl hpK
      · exact Or.inr ⟨⟨hp.1.1, by omega⟩, hp.2⟩
    have hnot : K ∉ (Finset.Icc 1 (K - 1)).filter Nat.Prime := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      omega
    calc ∑ p ∈ (Finset.Icc 1 K).filter Nat.Prime, c p
        ≤ ∑ p ∈ insert K ((Finset.Icc 1 (K - 1)).filter Nat.Prime), c p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hc0 p)
      _ = c K + ∑ p ∈ (Finset.Icc 1 (K - 1)).filter Nat.Prime, c p := Finset.sum_insert hnot
      _ ≤ _ := by linarith [hc2 K]
