import OMAReductions.R_oeis_a226607_R1

-- Credit: @PaulClark4AWC

open OMA.S_oeis_a226607

/-- Vacuous half: an even k is never coprime to 6. -/
theorem OMA.solution : OMA.R_oeis_a226607_R1.H1 := by
  intro k hev _ hcop
  exfalso
  have h2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero hev
  have h1 : Nat.gcd k 6 = 1 := hcop
  have : 2 ∣ Nat.gcd k 6 := Nat.dvd_gcd h2 (by norm_num)
  rw [h1] at this
  omega
