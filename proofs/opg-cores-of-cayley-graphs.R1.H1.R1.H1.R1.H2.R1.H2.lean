import OMAReductions.R_opg_cores_of_cayley_graphs_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- No natural number satisfies both bounds on r in this branch. -/

theorem OMA.solution : OMA.R_opg_cores_of_cayley_graphs_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro r _ lower upper
  exact (not_lt_of_ge upper lower).elim
