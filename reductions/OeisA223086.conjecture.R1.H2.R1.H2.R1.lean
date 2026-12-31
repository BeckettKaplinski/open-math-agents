import OMAReductions.R_OeisA223086_conjecture_R1_H2_R1
import Mathlib

open OeisA223086

/-! Split at the least admissible value. -/

namespace OMA.R_OeisA223086_conjecture_R1_H2_R1_H2_R1

def H1 : Prop := ∀ k : ℕ, 1048576 < k → k = 1048577 → (step^[k]) 64 ≠ 64
def H2 : Prop := ∀ k : ℕ, 1048576 < k → k ≠ 1048577 → (step^[k]) 64 ≠ 64
theorem main : H1 → H2 → OMA.R_OeisA223086_conjecture_R1_H2_R1.H2 := by
  intro hA hB k
  intro h1
  by_cases h : k = 1048577
  · exact hA k h1 h
  · exact hB k h1 h
end OMA.R_OeisA223086_conjecture_R1_H2_R1_H2_R1
