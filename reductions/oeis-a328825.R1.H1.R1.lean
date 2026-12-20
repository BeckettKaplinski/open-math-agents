import OMAReductions.R_oeis_a328825_R1
import Mathlib

open OMA.S_oeis_a328825

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a328825_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 0 < n → classNumber n = 3 → n = 1 → n ∈ ({23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379, 499, 547, 643, 652, 883, 907} : Finset ℕ)
def H2 : Prop := ∀ n : ℕ, 0 < n → classNumber n = 3 → n ≠ 1 → n ∈ ({23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379, 499, 547, 643, 652, 883, 907} : Finset ℕ)
theorem main : H1 → H2 → OMA.R_oeis_a328825_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 1
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_oeis_a328825_R1_H1_R1
