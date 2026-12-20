import OMAReductions.R_OeisA182126_conjecture2_R1
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_OeisA182126_conjecture2_R1_H1_R1

def H1 : Prop := ∀ k : ℕ, 60 < k → Nat.nth Nat.Prime (k + 2) ≤ 10000 → k = 61 → (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime k) * (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 2)
def H2 : Prop := ∀ k : ℕ, 60 < k → Nat.nth Nat.Prime (k + 2) ≤ 10000 → k ≠ 61 → (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime k) * (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 2)
theorem main : H1 → H2 → OMA.R_OeisA182126_conjecture2_R1.H1 := by
  intro hA hB k
  intro h1
  intro h2
  by_cases h : k = 61
  · exact hA k h1 h2 h
  · exact hB k h1 h2 h
end OMA.R_OeisA182126_conjecture2_R1_H1_R1
