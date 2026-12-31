import OMAReductions.R_oeis_a095231_R1
import Mathlib

open OMA.S_oeis_a095231
open ParallelA095231 OMA.S_oeis_a095231

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a095231_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, 1 ≤ k → ¬ (1 < k ∧ 10 ∣ k-1 ∧ (Nat.digits 10 ((k-1)/10+1)).length + 1 = (Nat.digits 10 k).length) → k = 1 → ∀ B : ℕ, ∃ n > B, n ∣ (state (n-1)).2 * 10^(Nat.digits 10 k).length + (k-1)
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ¬ (1 < k ∧ 10 ∣ k-1 ∧ (Nat.digits 10 ((k-1)/10+1)).length + 1 = (Nat.digits 10 k).length) → k ≠ 1 → ∀ B : ℕ, ∃ n > B, n ∣ (state (n-1)).2 * 10^(Nat.digits 10 k).length + (k-1)
theorem main : H1 → H2 → OMA.R_oeis_a095231_R1.H1 := by
  intro hA hB k
  intro h1
  intro h2
  by_cases h : k = 1
  · exact hA k h1 h2 h
  · exact hB k h1 h2 h
end OMA.R_oeis_a095231_R1_H1_R1
