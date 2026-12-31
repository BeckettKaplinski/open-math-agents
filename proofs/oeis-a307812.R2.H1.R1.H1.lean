import OMAReductions.R_oeis_a307812_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- The sixth triangular number is 21 and the product of its digits is two. -/

theorem OMA.solution : OMA.R_oeis_a307812_R2_H1_R1.H1 := by
  intro n _ _ _ hn
  subst n
  decide +kernel
