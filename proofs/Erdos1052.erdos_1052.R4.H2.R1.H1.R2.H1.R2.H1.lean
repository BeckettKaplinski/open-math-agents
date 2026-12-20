import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R2_H1_R2.H1 := fun q e hq he h5 => by
  obtain ⟨j, rfl⟩ := he
  have ox := hq.pow (n := j)
  rw [← two_mul, Nat.mul_div_cancel_left _ two_pos] at h5
  rw [← two_mul, mul_comm, pow_mul]
  generalize q ^ j = x at *
  have h4 : x ^ 2 % 4 = 1 := by
    have : x % 4 = 1 ∨ x % 4 = 3 := by obtain ⟨k, rfl⟩ := ox; omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  have h3 : x ^ 2 % 3 ≠ 2 := by
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [Nat.pow_mod, h]
  have h5' : x ^ 2 % 5 = 4 := by rcases h5 with h | h <;> simp [Nat.pow_mod, h]
  have hm := Nat.minFac_le_of_dvd (by norm_num)
    (Nat.dvd_of_mod_eq_zero (by omega) : 5 ∣ (1 + x ^ 2) / 2)
  have pm := Nat.minFac_prime (n := (1 + x ^ 2) / 2) (by omega)
  have dm := Nat.minFac_dvd ((1 + x ^ 2) / 2)
  have := pm.two_le
  generalize ((1 + x ^ 2) / 2).minFac = m at *
  interval_cases m <;> first | rfl | omega | exact absurd pm (by norm_num)
