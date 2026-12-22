import OMAReductions.R_mo_154025_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_mo_154025_R1_H2_R1.H1 := by
  intro S _ _ _ hpp hnc
  exfalso
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, hk, hcard⟩ := hpp
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p S := IsPGroup.of_card hcard.symm
  have hcent_nt : Nontrivial (Subgroup.center S) := hpg.center_nontrivial
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with hbot | htop
  · rw [hbot] at hcent_nt
    exact not_subsingleton (⊥ : Subgroup S) inferInstance
  · apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center S := by rw [htop]; trivial
    exact (Subgroup.mem_center_iff.mp ha b).symm
