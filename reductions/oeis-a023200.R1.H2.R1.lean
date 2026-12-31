import OMAReductions.R_oeis_a023200_R1
import Mathlib

open OMA.S_oeis_a023200

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a023200_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n = 1 → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ))
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 1 → (a (n + 1) : ℝ) < (a n : ℝ) ^ (1 + 1 / (n : ℝ))
theorem main : H1 → H2 → OMA.R_oeis_a023200_R1.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 1
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a023200_R1_H2_R1
