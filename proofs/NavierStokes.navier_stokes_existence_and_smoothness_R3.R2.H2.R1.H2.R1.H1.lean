import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H2_R1

/-!
# Proof of NavierStokes.navier_stokes_existence_and_smoothness_R3.R2.H2.R1.H2.R1.H1

Closes the empty lower branch `nu <= 0` and `0 < nu` by `linarith`.
-/

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H2_R1.H1 := by
  intro ν hle hgt
  linarith
