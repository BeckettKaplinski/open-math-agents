import OMAReductions.R_oeis_a227534_R1

-- Credit: @PaulClark4AWC

open OMA.S_oeis_a227534

/-- Vacuous half: every term is even by definition, so no odd n is a term. -/
theorem OMA.solution : OMA.R_oeis_a227534_R1.H2 := by
  intro n hodd hterm _
  exfalso
  obtain ⟨k, hk⟩ := hterm.1
  omega
