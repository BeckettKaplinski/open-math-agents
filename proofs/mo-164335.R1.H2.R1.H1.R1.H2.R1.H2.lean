import OMAReductions.R_mo_164335_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- No natural number satisfies both bounds on m in this branch. -/

theorem OMA.solution : OMA.R_mo_164335_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro m _ lower upper
  exact (not_lt_of_ge upper lower).elim
