import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/- No natural number satisfies both bounds on the left walk length u. -/

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro u _ lower _ upper
  exact (not_lt_of_ge (upper.trans (show 50 ≤ 75 by decide)) lower).elim
