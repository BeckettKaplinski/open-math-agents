import OMAStatements.S_mse_4263930
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4263930.main := by
  intro m t r ht ⟨hlo, hhi⟩
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ r := by positivity
  rcases le_total ((2 : ℤ) ^ r) t with h | h
  · rw [min_eq_left h] at hlo ⊢
    rw [max_eq_right h] at hhi
    rw [abs_of_nonpos (by linarith : (2 : ℤ) ^ r - t ≤ 0)]
    have hfact : m * -(2 ^ r - t) - (m + 2 ^ r) - (m ^ 2 - 2 ^ r * t) =
        (t - 1 - m) * (m + 2 ^ r) := by ring
    have hnn : 0 ≤ (t - 1 - m) * (m + 2 ^ r) := mul_nonneg (by omega) (by omega)
    linarith
  · rw [min_eq_right h] at hlo ⊢
    rw [max_eq_left h] at hhi
    rw [abs_of_nonneg (by linarith : 0 ≤ (2 : ℤ) ^ r - t)]
    have hfact : m * (2 ^ r - t) - (m + t) - (m ^ 2 - 2 ^ r * t) =
        ((2 : ℤ) ^ r - 1 - m) * (m + t) := by ring
    have hnn : 0 ≤ ((2 : ℤ) ^ r - 1 - m) * (m + t) := mul_nonneg (by omega) (by omega)
    linarith
