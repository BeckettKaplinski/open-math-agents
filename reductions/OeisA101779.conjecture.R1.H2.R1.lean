import OMAReductions.R_OeisA101779_conjecture_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_OeisA101779_conjecture_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 6 < n → n = 7 → ∃ k : ℕ, OeisA101779.Ak n k
def H2 : Prop := ∀ n : ℕ, 6 < n → n ≠ 7 → ∃ k : ℕ, OeisA101779.Ak n k
theorem main : H1 → H2 → OMA.R_OeisA101779_conjecture_R1.H2 := by
  intro hA hB n
  intro h1
  by_cases h : n = 7
  · exact hA n h1 h
  · exact hB n h1 h
end OMA.R_OeisA101779_conjecture_R1_H2_R1
