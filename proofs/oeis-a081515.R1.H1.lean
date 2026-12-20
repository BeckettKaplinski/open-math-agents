import OMAReductions.R_oeis_a081515_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.2 ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩



theorem OMA.solution : OMA.R_oeis_a081515_R1.H1 := fun n h1 h2 => by
  obtain ⟨g, -, a, b⟩ := ((by decide +kernel : ∀ n ≤ 70, n < 2 ∨ ∃ g < 21,
    pr (n * (n + 1) / 2 + g) = true ∧ ∀ j < g, ∃ r < n + 1, pr r = true ∧
      (n * (n + 1) / 2 + j) % r = 0 ∧ j + r < n + 1) n h2).resolve_left (by omega)
  refine ⟨_, pr_prime _ a, by omega, fun m h3 h4 => ?_⟩
  obtain ⟨r, hr, c, d, e⟩ := b (m - n * (n + 1) / 2) (by omega)
  rw [Nat.add_sub_cancel' h3] at d
  exact ⟨r, pr_prime _ c, Nat.dvd_of_mod_eq_zero d, by omega, by omega⟩
