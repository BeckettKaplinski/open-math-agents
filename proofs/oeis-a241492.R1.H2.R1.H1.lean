import OMAReductions.R_oeis_a241492_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a241492_R1_H2_R1.H1 := by
  intro p h1000 _ h42
  exact ⟨6, by omega, h42⟩
