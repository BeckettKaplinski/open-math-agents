import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- No natural number satisfies both bounds on n in this branch. -/

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n _ lower upper
  exact (not_lt_of_ge upper lower).elim
