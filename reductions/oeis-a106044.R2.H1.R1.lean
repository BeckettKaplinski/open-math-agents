import OMAReductions.R_oeis_a106044_R2
import Mathlib

open OMA.S_oeis_a106044

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a106044_R2_H1_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Nat.sqrt (Nat.nth Nat.Prime (n + 1)) = Nat.sqrt (Nat.nth Nat.Prime n) + 1 → n = 1 → Nat.nth Nat.Prime (n + 1) < Nat.nth Nat.Prime n + 2 * Nat.sqrt (Nat.nth Nat.Prime n) + 3
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Nat.sqrt (Nat.nth Nat.Prime (n + 1)) = Nat.sqrt (Nat.nth Nat.Prime n) + 1 → n ≠ 1 → Nat.nth Nat.Prime (n + 1) < Nat.nth Nat.Prime n + 2 * Nat.sqrt (Nat.nth Nat.Prime n) + 3
theorem main : H1 → H2 → OMA.R_oeis_a106044_R2.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 1
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_oeis_a106044_R2_H1_R1
