import OMAReductions.R_mo_284408_R1
import Mathlib

-- Credit: @benfavre

/-- The second half assumes the free group on two generators is empty, but `w`
is an element of it, so the hypothesis is contradictory. -/
theorem OMA.solution : OMA.R_mo_284408_R1.H2 := by
  intro w r s hc
  exact absurd (Nonempty.intro w) hc
