import OMAStatements.S_oeis_a269782

open OMA.S_oeis_a269782

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a269782.main) := by
  intro h
  have e := h.2.1
  have r := h.2.2.2.1 10 (by decide)
  norm_num [e 10 (by decide) (by decide), e 8 (by decide) (by decide),
    e 6 (by decide) (by decide), show a 4 = 9 by decide +kernel] at r
