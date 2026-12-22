import OMAReductions.R_oeis_a059044_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a059044_R1_H1_R1.H1 := by
  intro L a M hL _ hnc hloc
  exfalso
  let q : ℕ := (Nat.gcd a M).minFac
  have hqp : q.Prime := Nat.minFac_prime hnc
  have hqa : q ∣ a := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left a M)
  have hqM : q ∣ M := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right a M)
  obtain ⟨t, ht⟩ := hloc q hqp
  have h0 : 0 < L := by omega
  apply ht 0 h0
  rw [zero_mul, add_zero]
  exact dvd_add hqa (dvd_mul_of_dvd_left hqM t)
