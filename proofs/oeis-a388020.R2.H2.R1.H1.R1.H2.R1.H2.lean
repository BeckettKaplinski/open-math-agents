import OMAReductions.R_oeis_a388020_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- No natural number satisfies both bounds on q in this branch. -/

theorem OMA.solution : OMA.R_oeis_a388020_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro q _ _ lower upper
  exact (not_lt_of_ge upper lower).elim
