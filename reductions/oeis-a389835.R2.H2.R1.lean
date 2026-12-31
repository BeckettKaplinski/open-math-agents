import OMAReductions.R_oeis_a389835_R2
import Mathlib

open OMA.S_oeis_a389835

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a389835_R2_H2_R1

def H1 : Prop := ∀ k : ℕ, 4366 < k → k = 4367 → 17 * wt (Nat.fib k) ≤ 9 * (Nat.digits 2 (Nat.fib k)).length
def H2 : Prop := ∀ k : ℕ, 4366 < k → k ≠ 4367 → 17 * wt (Nat.fib k) ≤ 9 * (Nat.digits 2 (Nat.fib k)).length
theorem main : H1 → H2 → OMA.R_oeis_a389835_R2.H2 := by
  intro hA hB k
  intro h1
  by_cases h : k = 4367
  · exact hA k h1 h
  · exact hB k h1 h
end OMA.R_oeis_a389835_R2_H2_R1
