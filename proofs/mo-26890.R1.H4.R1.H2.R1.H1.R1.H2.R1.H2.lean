import OMAReductions.R_mo_26890_R1_H4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- No natural number satisfies both bounds on k in this branch. -/

theorem OMA.solution : OMA.R_mo_26890_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro k _ lower upper
  exact (not_lt_of_ge upper lower).elim
