import OMAReductions.R_oeis_a057368_R1_H3_R1_H1_R1
import Mathlib

def pr (x : ℕ) : Bool := Nat.ble 2 x && if x < 10201 then
    (List.range' 2 (x.sqrt - 1)).all fun m => Nat.blt 0 (x % m)
  else Nat.blt x 100020001 && Nat.beq (x.gcd (Nat.factorial 10000)) 1
theorem pr_prime (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.and_eq_true, Nat.ble_eq] at h
  split_ifs at h
  · simp only [List.all_eq_true, List.mem_range'_1, Nat.blt_eq] at h
    exact Nat.prime_def_le_sqrt.2
      ⟨h.1, fun m a b d => (h.2 m ⟨a, by omega⟩).ne' (Nat.mod_eq_zero_of_dvd d)⟩
  · simp only [Bool.and_eq_true, Nat.blt_eq] at h
    by_contra hn
    have := Nat.minFac_sq_le_self (by omega) hn
    have hd := Nat.dvd_gcd (Nat.minFac_dvd x)
      (Nat.dvd_factorial (Nat.minFac_pos x) (by nlinarith : x.minFac ≤ 10000))
    rw [Nat.eq_of_beq_eq_true h.2.2] at hd
    exact (Nat.minFac_prime (by omega)).one_lt.ne' (Nat.dvd_one.1 hd)


set_option maxHeartbeats 4000000 in
theorem T0 : ∀ c < 51, ∀ i < 100, 5000 < 100 * c + i ∨ (100 * c + i) % 8 ≠ 5 ∨ ∃ b < 101, 1 ≤ b ∧ b ≤ (100 * c
  + i) ∧ pr ((100 * c + i) ^ 2 + b ^ 2) = true := by
  intro c hc
  interval_cases c <;> decide +kernel

theorem T : ∀ n ≤ 5000, n % 8 ≠ 5 ∨ ∃ b < 101, 1 ≤ b ∧ b ≤ n ∧ pr (n ^ 2 + b ^ 2) = true := fun n h => by
  have t := T0 (n / 100) (by omega) (n % 100) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at t
  exact t.resolve_left (by omega)

theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1_H1_R1.H2 := fun n _ h1 h2 => by
  obtain ⟨b, -, a, c, d⟩ := (T n h2).resolve_left (not_not.2 h1)
  exact ⟨b, a, c, pr_prime _ d⟩
