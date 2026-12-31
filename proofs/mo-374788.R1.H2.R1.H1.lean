import OMAReductions.R_mo_374788_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Evaluate the divisibility claim at the specified integer. -/

theorem OMA.solution : OMA.R_mo_374788_R1_H2_R1.H1 := by
  intro p _ _ eq
  subst p
  decide +kernel
