import OMAReductions.R_oeis_a114785_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-
Certifies `OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H2_R1.H1`:
Since there are only `62` primes `≤ 300`, `Nat.count Nat.Prime 301 = 62 < 99`,
so `300 < Nat.nth Nat.Prime 99 = prime 100`. Thus `p ≤ 300` and `prime 100 < p`
are contradictory.
-/

open OMA.S_oeis_a114785

private lemma count_prime_301 : Nat.count Nat.Prime 301 = 62 := by
  rw [Nat.count_eq_card_filter_range]
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p _ hp300 _ hgt _ _
  have h100 : 300 < prime 100 := by
    unfold prime
    change 300 < Nat.nth Nat.Prime 99
    by_contra hle
    have hlt : Nat.nth Nat.Prime 99 < 301 := by omega
    have hcnt : 99 < Nat.count Nat.Prime 301 := by
      rw [← Nat.count_nth_of_infinite Nat.infinite_setOf_prime 99]
      exact Nat.count_strict_mono (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime 99) hlt
    rw [count_prime_301] at hcnt
    omega
  omega
