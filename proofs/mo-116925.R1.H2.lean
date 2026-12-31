import OMAReductions.R_mo_116925_R1
import Mathlib

-- Credit: @benfavre

/-- The second half assumes there is no complex polynomial at all, but `p` is one,
so the hypothesis is contradictory and the half holds vacuously. -/
theorem OMA.solution : OMA.R_mo_116925_R1.H2 := by
  intro p hc _ _
  exact absurd (Nonempty.intro p) hc
