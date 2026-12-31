import OMAReductions.R_OeisA78729_conjecture_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_OeisA78729_conjecture_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → OeisA78729.a n = 0 → n = 1 → n = 4
def H2 : Prop := ∀ n : ℕ, 0 < n → OeisA78729.a n = 0 → n ≠ 1 → n = 4
theorem main : H1 → H2 → OMA.R_OeisA78729_conjecture_R1.H2 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 1
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_OeisA78729_conjecture_R1_H2_R1
