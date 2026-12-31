import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R2_H1_R1

/-!
# Proof of JacobianConjecture.jacobian_conjecture_two_variables.R1.H1.R1.H2.R1.H2.R2.H1.R1.H1

Closes the empty branch where a field `K` of characteristic zero is assumed
finite (`CharZero` implies `Infinite`, contradicting `Finite K`).
-/

theorem OMA.solution : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R1_H1_R1_H2_R1_H2_R2_H1_R1.H1 := by
  intro K _ _ _ _ _
  exact False.elim (not_finite K)
