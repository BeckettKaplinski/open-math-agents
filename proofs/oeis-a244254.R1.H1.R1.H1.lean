import OMAReductions.R_oeis_a244254_R1_H1_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a244254_R1_H1_R1.H1 := by
  intro m d Q r _ _ _ hnc _ hloc _
  exfalso
  let p : ℕ := (Nat.gcd Q r).minFac
  have hpp : p.Prime := Nat.minFac_prime hnc
  have hpQ : p ∣ Q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left Q r)
  have hpr : p ∣ r := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right Q r)
  obtain ⟨t, ht⟩ := hloc p hpp
  apply ht 0 (Nat.zero_le m)
  rw [zero_mul, add_zero]
  exact dvd_add (dvd_mul_of_dvd_left hpQ t) hpr
