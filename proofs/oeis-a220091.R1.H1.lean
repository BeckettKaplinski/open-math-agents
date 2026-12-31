import OMAReductions.R_oeis_a220091_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



set_option maxHeartbeats 4000000 in
theorem T0 : ∀ c < 83, ∀ i < 100, 8270 < 100 * c + i ∨ (100 * c + i) < 8070 ∨ (100 * c + i) % 2 = 1 ∨ ∃ q <
  908, 2 * q < (100 * c + i) ∧ pr q = true ∧ pr (6 * q - 1) = true ∧ pr (6 * q + 1) = true ∧ pr
  ((100 * c + i) - q) = true := by
  intro c hc
  interval_cases c <;> decide +kernel

theorem T : ∀ n ≤ 8270, n < 8070 ∨ n % 2 = 1 ∨ ∃ q < 908, 2 * q < n ∧ pr q = true ∧ pr (6 * q - 1) = true ∧
  pr (6 * q + 1) = true ∧ pr (n - q) = true := fun n h => by
  have t := T0 (n / 100) (by omega) (n % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at t
  exact t.resolve_left (by omega)

theorem OMA.solution : OMA.R_oeis_a220091_R1.H1 := fun n h h1 => by
  obtain ⟨e, e'⟩ : n % 2 = 0 ∧ 8070 ≤ n := by
    rcases h1 with ⟨a, b⟩ | ⟨-, b⟩
    · exact ⟨Nat.even_iff.1 a, b⟩
    · omega
  obtain ⟨q, -, a, b, c, d, f⟩ := ((T n h).resolve_left (by omega)).resolve_left (by omega)
  exact ⟨_, q, pr_prime _ f, pr_prime _ b, by omega, pr_prime _ c, pr_prime _ d, by rw [e]; omega⟩
