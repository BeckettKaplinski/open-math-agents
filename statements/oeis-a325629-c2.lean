-- corrects: oeis-a325629
import Mathlib

namespace OMA.S_oeis_a325629_c2

open Real

/-- Surface area of the unit n-sphere divided by the solid angle of one
n-dimensional degree. Here (√π)^(n+1) represents π^((n+1)/2). -/
noncomputable def degrees (n : ℕ) : ℝ :=
  (2 * (√π) ^ (n + 1) / Gamma (((n : ℝ) + 1) / 2)) / (π / 180) ^ n

/-- OEIS A325629. -/
noncomputable def a (n : ℕ) : ℕ := ⌊degrees n⌋₊

theorem main : ∀ n : ℕ, a n ≤ a 20626 := by sorry

end OMA.S_oeis_a325629_c2
