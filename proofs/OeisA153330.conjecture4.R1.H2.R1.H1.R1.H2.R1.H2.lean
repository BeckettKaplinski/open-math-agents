import OMAReductions.R_OeisA153330_conjecture4_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- No natural number satisfies both bounds on x in this branch. -/

theorem OMA.solution : OMA.R_OeisA153330_conjecture4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x _ lower upper
  exact (not_lt_of_ge upper lower).elim
