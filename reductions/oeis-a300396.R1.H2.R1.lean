import OMAReductions.R_oeis_a300396_R1
import Mathlib

open OMA.S_oeis_a300396

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a300396_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ 4 ∣ n → n ∉ ([2,5,6,10,13,14,22,25,29,30,38,46,59,61,79,91,95,101,103,1315,1774] : List ℕ) → n = 2 → 1 < a n
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ 4 ∣ n → n ∉ ([2,5,6,10,13,14,22,25,29,30,38,46,59,61,79,91,95,101,103,1315,1774] : List ℕ) → n ≠ 2 → 1 < a n
theorem main : H1 → H2 → OMA.R_oeis_a300396_R1.H2 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  by_cases h : n = 2
  · exact hA n h1 h2 h3 h
  · exact hB n h1 h2 h3 h
end OMA.R_oeis_a300396_R1_H2_R1
