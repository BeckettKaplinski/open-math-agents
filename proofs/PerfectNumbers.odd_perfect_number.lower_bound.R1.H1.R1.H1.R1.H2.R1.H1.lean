import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-
Certifies `OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1.H1`:
For `n ≤ 300` with `n.Perfect` (hence `0 < n`), `11^6 * 13^4 * 17^2 * 19^4 * 23^4 > 300`
cannot divide `n`.
-/

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hle _ hperf _ _ _ _ hdvd
  have hle' := Nat.le_of_dvd hperf.2 hdvd
  omega
