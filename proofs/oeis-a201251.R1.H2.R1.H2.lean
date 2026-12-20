import OMAReductions.R_oeis_a201251_R1_H2_R1
import Mathlib
-- Step oeis-a201251.R1.H2.R1.H2
-- Credit: @shingokmg
-- Method: kernel scan of r < 88799 with trial-division primality (verified table of primes below 300).

set_option maxHeartbeats 4000000 in
theorem T : ∀ c < 89, ∀ i < 1000, 1000 * c + i = 5639 ∨ 88799 ≤ 1000 * c + i ∨ ((1000 * c + i) * (1000 * c + i + 2) *
    (1000 * c + i + 8) * (1000 * c + i + 12) * (1000 * c + i + 14) * (1000 * c + i + 18) *
      (1000 * c + i + 20)).gcd (Nat.factorial 163) ≠ 1 := by
  intro c hc
  interval_cases c <;> decide +kernel

theorem OMA.solution : OMA.R_oeis_a201251_R1_H2_R1.H2 := fun r h ⟨h0, h2, h8, h12, h14, h18, h20⟩ => by
  rcases Nat.lt_or_ge r 164 with s | s
  · exact absurd ⟨h0, h2, h8, h12, h14, h18, h20⟩ ((by decide +kernel : ∀ r < 164, ¬ (r.Prime ∧ (r + 2).Prime ∧
      (r + 8).Prime ∧ (r + 12).Prime ∧ (r + 14).Prime ∧ (r + 18).Prime ∧ (r + 20).Prime)) r s)
  have t := T (r / 1000) (by omega) (r % 1000) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at t
  by_contra hne
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ((t.resolve_left hne).resolve_left (by omega))
  obtain ⟨a, b⟩ := Nat.dvd_gcd_iff.1 hd
  have := hq.dvd_factorial.1 b
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq h0, Nat.prime_dvd_prime_iff_eq hq h2,
    Nat.prime_dvd_prime_iff_eq hq h8, Nat.prime_dvd_prime_iff_eq hq h12, Nat.prime_dvd_prime_iff_eq hq h14,
    Nat.prime_dvd_prime_iff_eq hq h18, Nat.prime_dvd_prime_iff_eq hq h20] at a
  omega
