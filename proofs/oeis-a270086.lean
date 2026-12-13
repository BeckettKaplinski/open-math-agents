import OMAStatements.S_oeis_a270086

open OMA.S_oeis_a270086

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270086.main) := by
  intro h
  have f := h.1
  have r := h.2.2.2.1 9 (by decide)
  norm_num [f 9 (by decide), f 8 (by decide), f 7 (by decide),
    f 6 (by decide), f 5 (by decide), show a 4 = 87 by decide +kernel] at r
