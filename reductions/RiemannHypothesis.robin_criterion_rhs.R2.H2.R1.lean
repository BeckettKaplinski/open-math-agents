import OMAReductions.R_RiemannHypothesis_robin_criterion_rhs_R2
import Mathlib

open Real
open scoped ArithmeticFunction.sigma

/-! Split at the least admissible value. -/

namespace OMA.R_RiemannHypothesis_robin_criterion_rhs_R2_H2_R1

def H1 : Prop := ∀ n : ℕ, 5040 < n → ¬ n.Prime → n = 5041 → (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)
def H2 : Prop := ∀ n : ℕ, 5040 < n → ¬ n.Prime → n ≠ 5041 → (σ 1 n : ℝ) < exp eulerMascheroniConstant * n * log (log n)
theorem main : H1 → H2 → OMA.R_RiemannHypothesis_robin_criterion_rhs_R2.H2 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 5041
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_RiemannHypothesis_robin_criterion_rhs_R2_H2_R1
