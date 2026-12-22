import OMAReductions.R_oeis_a372529_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a372529_R1_H2_R1.H1 := by
  intro _ _ _ _ r hr hout hpoly
  exfalso
  rcases hout with hle | hge
  · have hr2 : r ^ 2 ≤ 1 / 4 := by nlinarith
    have hr3 : r ^ 3 ≤ 1 / 8 := by nlinarith
    linarith
  · have hr2 : 1 ≤ r ^ 2 := by nlinarith
    have hr3 : 1 ≤ r ^ 3 := by nlinarith
    linarith
