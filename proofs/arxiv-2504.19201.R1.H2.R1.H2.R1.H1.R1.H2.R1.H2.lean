import OMAReductions.R_arxiv_2504_19201_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- No natural number satisfies both bounds on n in this branch. -/

theorem OMA.solution : OMA.R_arxiv_2504_19201_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n _ lower upper
  exact (not_lt_of_ge upper lower).elim
