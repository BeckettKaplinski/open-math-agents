import OMAReductions.R_oeis_a087707_R1_H2_R1_H2_R1_H4_R1

-- Step oeis-a087707.R1.H2.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a087707.R1.H2.R1.H2.R1.H4.R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A087707
-- Uses iter_f, iter_ge and iter_periodic from oeis-a087707.R1.H2.R1.
open OMA.R_oeis_a087707_R1_H2_R1
open OMA.S_oeis_a087707

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_oeis_a087707_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n hn _ _ _ hr
  have table : ∀ r ∈ ({1376, 4238, 4931, 5696, 6389, 6479, 7937, 11492,       12950, 15866, 17324, 21869, 22427, 23327, 23885, 26234,       27692, 28430, 29888, 32795, 32804, 34253, 34262, 37169,       38627, 39365, 40823, 43730, 45188, 45791, 47249, 48032,       49490, 52352, 53810, 54593, 56051, 56726, 58184, 58967} : Finset ℕ),
      (fun k : ℕ => (5*k+2)/3)^[9] r % 3 = 0 := by
    decide +kernel
  have hres := table _ hr
  have hp := iter_periodic (3 * (n / 59049)) (n % 59049) 9 (by decide)
  rw [show 19683 * (3 * (n / 59049)) + n % 59049 = n by omega] at hp
  have hdiv : 3 ∣ (fun k : ℕ => (5*k+2)/3)^[9] n := by
    rw [hp]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (Nat.dvd_of_mod_eq_zero hres)
  obtain ⟨t, ht⟩ := hdiv
  have hge := iter_ge n 9
  rw [ht] at hge
  have h10 : f^[9+1] (n : ℚ) = ((5*t : ℕ) : ℚ) := by
    rw [iter_f, ht]
    push_cast
    ring
  refine ⟨9+1, ?_, ?_⟩
  · rw [h10, Rat.den_natCast]
  · rw [h10]
    exact_mod_cast (show n < 5*t by omega)
