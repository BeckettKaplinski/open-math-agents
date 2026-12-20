import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R1
-- Step Erdos1052.erdos_1052.R4.H2.R3.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H2.R3.H3.R1.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R3_H3_R1_H2_R1.H1 := fun n =>
  ⟨fun h => ⟨h.2, OMA.R_Erdos1052_erdos_1052_R4.balance_eq h⟩, fun ⟨hp, hs⟩ => ⟨by
    have e : n.properDivisors.filter (fun d => d.Coprime (n / d)) = Erdos1052.properUnitaryDivisors n := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_properDivisors, Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
      exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨Nat.pos_of_dvd_of_pos a hp, b⟩, a, c⟩, fun ⟨⟨_, b⟩, a, c⟩ => ⟨⟨a, b⟩, c⟩⟩
    have := OMA.R_Erdos1052_erdos_1052_R4.usig_eq_prod hp.ne'
    rw [hs, ← Nat.insert_self_properDivisors hp.ne', Finset.sum_insert Nat.self_notMem_properDivisors,
      ← Finset.sum_filter, e, Nat.div_self hp, if_pos (Nat.coprime_one_right n)] at this
    omega, hp⟩⟩
