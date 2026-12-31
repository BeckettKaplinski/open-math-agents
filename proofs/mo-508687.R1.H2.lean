import OMAReductions.R_mo_508687_R1
import Mathlib

-- Credit: @bigdegenenergy
-- This step is vacuous: it assumes that there is no simplicial set, but it is also given
-- the simplicial set X. All the mathematical content of the root problem is in step H1.

theorem OMA.solution : OMA.R_mo_508687_R1.H2 := by
  intro X p hc
  exact (hc ⟨X⟩).elim
