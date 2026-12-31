import OMAReductions.R_oeis_a275168_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a275168_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 182842 < n → n = 182843 → ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2
def H2 : Prop := ∀ n : ℕ, 182842 < n → n ≠ 182843 → ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2
theorem main : H1 → H2 → OMA.R_oeis_a275168_R1.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 182843
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_oeis_a275168_R1_H2_R1
