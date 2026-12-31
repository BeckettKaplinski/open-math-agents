import OMAReductions.R_oeis_a386425_R1

-- Credit: @PaulClark4AWC

open OMA.S_oeis_a386425

/-- Vacuous half: every member of A386425 is odd, so none leaves remainder 0 mod 2. -/
theorem OMA.solution : OMA.R_oeis_a386425_R1.H1 := by
  intro k hev hk
  exfalso
  have hodd := hk.1
  rw [Nat.odd_iff] at hodd
  omega
