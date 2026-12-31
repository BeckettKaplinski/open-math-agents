import OMAReductions.R_oeis_a240886_R1_H3_R2
import Mathlib

open Real
open Finset
open OMA.R_oeis_a240886_R1

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a240886_R1_H3_R2_H1_R1

def H1 : Prop := ∀ number : ℕ, 442414 ≤ number → number ≤ 3^1760 → number = 442414 → (number.primeCounting : ℝ)*(Real.log (number : ℝ)-11/10) ≤ (number : ℝ)
def H2 : Prop := ∀ number : ℕ, 442414 ≤ number → number ≤ 3^1760 → number ≠ 442414 → (number.primeCounting : ℝ)*(Real.log (number : ℝ)-11/10) ≤ (number : ℝ)
theorem main : H1 → H2 → OMA.R_oeis_a240886_R1_H3_R2.H1 := by
  intro hA hB number
  intro h1
  intro h2
  by_cases h : number = 442414
  · exact hA number h1 h2 h
  · exact hB number h1 h2 h
end OMA.R_oeis_a240886_R1_H3_R2_H1_R1
