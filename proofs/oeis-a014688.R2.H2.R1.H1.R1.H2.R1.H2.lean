import OMAReductions.R_oeis_a014688_R2_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- No modulus satisfies the two endpoint bounds in this branch. -/

theorem OMA.solution : OMA.R_oeis_a014688_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro q _ lo hi
  exact (not_lt_of_ge hi lo).elim
