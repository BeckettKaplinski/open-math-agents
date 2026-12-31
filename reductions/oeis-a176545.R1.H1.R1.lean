import OMAReductions.R_oeis_a176545_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a176545_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, 45 < k → k % 2 = 0 → (2 * k ^ 2 + 14 * k + 5).Prime → k = 46 → ¬ (2 ^ (2 * k ^ 2 + 14 * k + 5) - 1).Prime
def H2 : Prop := ∀ k : ℕ, 45 < k → k % 2 = 0 → (2 * k ^ 2 + 14 * k + 5).Prime → k ≠ 46 → ¬ (2 ^ (2 * k ^ 2 + 14 * k + 5) - 1).Prime
theorem main : H1 → H2 → OMA.R_oeis_a176545_R1.H1 := by
  intro hA hB k
  intro h1
  intro h2
  intro h3
  by_cases h : k = 46
  · exact hA k h1 h2 h3 h
  · exact hB k h1 h2 h3 h
end OMA.R_oeis_a176545_R1_H1_R1
