import OMAReductions.R_mo_221678_R1
import Mathlib

-- Credit: @benfavre

/-- The second half assumes the group is empty, but a group contains its identity,
so the hypothesis is contradictory and the half holds vacuously. -/
theorem OMA.solution : OMA.R_mo_221678_R1.H2 := by
  intro G _ S₀ hc _ _
  exact absurd (Nonempty.intro (1 : G)) hc
