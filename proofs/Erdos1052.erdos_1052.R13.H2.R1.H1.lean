import OMAReductions.R_Erdos1052_erdos_1052_R13_H2_R1
-- Step Erdos1052.erdos_1052.R13.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R13.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R13_H2_R1.H1 := fun n =>
  ⟨fun h => ⟨h.2, OMA.R_Erdos1052_erdos_1052_R13.prod_eq_two_mul h⟩, fun ⟨hp, hs⟩ => ⟨by
    have := OMA.R_Erdos1052_erdos_1052_R13.sum_udiv_eq_prod hp.ne'
    rw [hs, ← Finset.sum_erase_add _ _ (OMA.R_Erdos1052_erdos_1052_R13.self_mem_udiv hp.ne'),
      ← OMA.R_Erdos1052_erdos_1052_R13.proper_eq_erase] at this
    omega, hp⟩⟩
