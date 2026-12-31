import OMAReductions.R_oeis_a262922_R3_H1_R3_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- No natural number satisfies both bounds on R in this branch. -/

theorem OMA.solution : OMA.R_oeis_a262922_R3_H1_R3_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro R _ _ lower upper
  exact (not_lt_of_ge upper lower).elim
