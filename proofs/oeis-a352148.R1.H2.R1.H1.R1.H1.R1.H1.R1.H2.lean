import OMAReductions.R_oeis_a352148_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- The coefficient is a single nonzero decimal digit, so this
   interval for it is empty regardless of the root and multiplier. -/

theorem OMA.solution : OMA.R_oeis_a352148_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro d _ _ lo _ _ hi
  exact (not_lt_of_ge (hi.trans (show 9 ≤ 75 by decide)) lo).elim
