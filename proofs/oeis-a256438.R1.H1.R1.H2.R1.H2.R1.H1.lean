import OMAReductions.R_oeis_a256438_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/- Bound the square root first, then evaluate two successive divisor sums. -/

open ArithmeticFunction

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a256438_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi odd sq
  obtain ⟨m, rfl⟩ := sq
  have lower : 15 ≤ m := by
    by_contra! h
    have := Nat.mul_self_le_mul_self (show m ≤ 14 by omega)
    omega
  have upper : m ≤ 20 := by
    by_contra! h
    have := Nat.mul_self_le_mul_self (show 21 ≤ m by omega)
    omega
  have hm : Odd m := (Nat.odd_mul.mp odd).1
  have h : m = 15 ∨ m = 17 ∨ m = 19 := by
    obtain ⟨z, hz⟩ := hm
    omega
  rcases h with rfl | rfl | rfl <;> decide +kernel
