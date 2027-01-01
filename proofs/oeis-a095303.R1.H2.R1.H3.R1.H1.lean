import OMAReductions.R_oeis_a095303_R1_H2_R1_H3_R1
import Mathlib

theorem OMA.solution :
    OMA.R_oeis_a095303_R1_H2_R1_H3_R1.H1 := by
  intro x y m _ _ h3 hm heq
  rcases hm with ⟨k, rfl⟩
  have hdvd : 3 ∣ y ^ (2 * k + 1) := dvd_pow h3 (by omega)
  have hrhs : (y ^ (2 * k + 1) + 2) % 3 = 2 := by omega
  have hlhs : (x ^ 2) % 3 = 0 ∨ (x ^ 2) % 3 = 1 := by
    rw [sq, Nat.mul_mod]
    have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases hx with h | h | h <;> rw [h] <;> omega
  rw [← heq] at hrhs
  omega
