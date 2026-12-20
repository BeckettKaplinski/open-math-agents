import OMAReductions.R_oeis_a302564_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



set_option maxHeartbeats 4000000 in
theorem T0 : ∀ c < 51, ∀ i < 100, 5000 < 100 * c + i ∨ (100 * c + i) < 3 ∨ ∃ q < 140, 2 * q ≤ 2 * (100 * c +
  i) + 1 ∧ pr q = true ∧ pr (2 * (100 * c + i) + 1 - 2 * q) = true := by
  intro c hc
  interval_cases c <;> decide +kernel

theorem T : ∀ n ≤ 5000, n < 3 ∨ ∃ q < 140, 2 * q ≤ 2 * n + 1 ∧ pr q = true ∧ pr (2 * n + 1 - 2 * q) = true :=
  fun n h => by
  have t := T0 (n / 100) (by omega) (n % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at t
  exact t.resolve_left (by omega)

theorem OMA.solution : OMA.R_oeis_a302564_R1.H1 := fun n h1 h2 => by
  obtain ⟨q, -, a, b, c⟩ := (T n h2).resolve_left (by omega)
  exact ⟨_, q, pr_prime _ c, pr_prime _ b, by omega⟩
