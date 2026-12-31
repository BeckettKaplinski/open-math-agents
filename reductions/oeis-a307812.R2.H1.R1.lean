import OMAReductions.R_oeis_a307812_R2
import Mathlib


/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a307812_R2_H1_R1

def H1 : Prop := ∀ n : ℕ, 6 ≤ n → 2 ∣ n → ¬ 20 ∣ n → n = 6 → (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → 2 ∣ n → ¬ 20 ∣ n → n ≠ 6 → (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n
theorem main : H1 → H2 → OMA.R_oeis_a307812_R2.H1 := by
  intro hA hB n
  intro h1
  intro h2
  intro h3
  by_cases h : n = 6
  · exact hA n h1 h2 h3 h
  · exact hB n h1 h2 h3 h
end OMA.R_oeis_a307812_R2_H1_R1
