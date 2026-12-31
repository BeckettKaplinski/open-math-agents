import OMAReductions.R_mo_374788_R1
import Mathlib

set_option maxHeartbeats 4000000 in
theorem T0 : ∀ c < 41, ∀ i < 100, 4000 < 100 * c + i ∨ (100 * c + i) ≤ 2 ∨ (2 ^ ((100 * c + i) - 1) - 1) %
  (100 * c + i) ^ 3 ≠ 0 := by
  intro c hc
  interval_cases c <;> decide +kernel

theorem T : ∀ p ≤ 4000, p ≤ 2 ∨ (2 ^ (p - 1) - 1) % p ^ 3 ≠ 0 := fun p h => by
  have t := T0 (p / 100) (by omega) (p % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at t
  exact t.resolve_left (by omega)

theorem OMA.solution : OMA.R_mo_374788_R1.H1 := fun p hp h2 h h3 =>
  (T p h).elim
    (fun g => by have := hp.two_le; omega) fun g => g (Nat.mod_eq_zero_of_dvd h3)
