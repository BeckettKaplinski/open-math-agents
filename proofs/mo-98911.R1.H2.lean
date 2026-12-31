import OMAReductions.R_mo_98911_R1
import Mathlib

-- Credit: @benfavre

/-- The second half assumes there is no von Neumann algebra on `H` at all, but `M`
is one, so the hypothesis is contradictory and the half holds vacuously. -/
theorem OMA.solution : OMA.R_mo_98911_R1.H2 := by
  intro M N h hc _ _ _
  exact absurd (Nonempty.intro M) hc
