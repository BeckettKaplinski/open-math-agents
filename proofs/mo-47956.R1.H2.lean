import OMAReductions.R_mo_47956_R1
import Mathlib

-- Credit: @benfavre

/-- The second half assumes there is no family at all, but `N` is one,
so the hypothesis is contradictory and the half holds vacuously. -/
theorem OMA.solution : OMA.R_mo_47956_R1.H2 := by
  intro N M hc _ _ _ _
  exact absurd (Nonempty.intro N) hc
