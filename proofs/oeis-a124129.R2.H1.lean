import OMAReductions.R_oeis_a124129_R2
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



set_option maxHeartbeats 4000000 in
theorem T0 : ∀ c < 101, ∀ i < 100, 10000 < 100 * c + i ∨ (100 * c + i) ≤ 113 ∨ (∃ d < 98, 1 < d ∧ d < (100 * c
  + i) ∧ (100 * c + i) % d = 0) ∨ ∃ k < 37, 0 < k ∧ k ^ 2 < (100 * c + i) ∧ pr ((100 * c + i) +
  k) = true := by
  intro c hc
  interval_cases c <;> decide +kernel

theorem T : ∀ p ≤ 10000, p ≤ 113 ∨ (∃ d < 98, 1 < d ∧ d < p ∧ p % d = 0) ∨ ∃ k < 37, 0 < k ∧ k ^ 2 < p ∧ pr
  (p + k) = true := fun p h => by
  have t := T0 (p / 100) (by omega) (p % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at t
  exact t.resolve_left (by omega)

theorem OMA.solution : OMA.R_oeis_a124129_R2.H1 := fun p hp h1 h2 => by
  obtain ⟨d, -, a, b, c⟩ | ⟨k, -, a, b, c⟩ := (T p h2).resolve_left (by omega)
  · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero c)
    omega
  · exact ⟨_, pr_prime _ c, by omega, by rwa [Nat.add_sub_cancel_left]⟩
