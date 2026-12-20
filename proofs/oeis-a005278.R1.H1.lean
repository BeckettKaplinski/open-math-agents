import OMAReductions.R_oeis_a005278_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



set_option maxHeartbeats 4000000 in
theorem T0 : ∀ c < 101, ∀ i < 100, 10000 < 100 * c + i ∨ (100 * c + i) ≤ 1 ∨ (100 * c + i) % 2 = 0 ∨ (100 * c
  + i) = 3 ∨ (100 * c + i) = 5 ∨ ∃ p < 174, 2 * p < (100 * c + i) + 1 ∧ pr p = true ∧ pr ((100 *
  c + i) + 1 - p) = true := by
  intro c hc
  interval_cases c <;> decide +kernel

theorem T : ∀ k ≤ 10000, k ≤ 1 ∨ k % 2 = 0 ∨ k = 3 ∨ k = 5 ∨ ∃ p < 174, 2 * p < k + 1 ∧ pr p = true ∧ pr (k +
  1 - p) = true := fun k h => by
  have t := T0 (k / 100) (by omega) (k % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at t
  exact t.resolve_left (by omega)

theorem OMA.solution : OMA.R_oeis_a005278_R1.H1 := fun k o h1 hk h => by
  rcases T k h with g | g | g | g | ⟨p, -, a, b, c⟩
  · omega
  · have := Nat.odd_iff.1 o
    omega
  · subst g
    exact absurd Nat.prime_three hk
  · subst g
    exact absurd Nat.prime_five hk
  · exact ⟨p, _, pr_prime _ b, pr_prime _ c, by omega, by omega⟩
