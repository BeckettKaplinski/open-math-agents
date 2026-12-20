import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R15_H3_R1
-- Step Erdos1052.erdos_1052.R3.H2.R15.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R3.H2.R15.H3.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R15_H3_R1.H1 := fun n =>
  ⟨fun h => ⟨h.2, OMA.R_Erdos1052_erdos_1052_R3_H2_R15.unitary_perfect_balance h⟩, fun ⟨hp, hs⟩ => ⟨by
    have := OMA.R_Erdos1052_erdos_1052_R3_H2_R15.unitary_euler_product n hp
    rw [hs, ← Finset.Ico_insert_right hp, Finset.filter_insert,
      if_pos ⟨dvd_rfl, by simp [Nat.div_self hp]⟩, Finset.sum_insert (by simp)] at this
    unfold Erdos1052.properUnitaryDivisors
    omega, hp⟩⟩
