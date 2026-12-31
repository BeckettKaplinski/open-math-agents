import OMAStatements.S_oeis_a303428_c2

-- Reduction oeis-a303428-c2.R1 of A303428: Number of ways to write n as x*(3*x-2) + y*(3*y-2) + 3^u + 3^v, where x,y,u,v are integers with x <= y and 0 <= u <= v.
-- Credit: @adavidzh

namespace OMA.R_oeis_a303428_c2_R1
open OMA.S_oeis_a303428_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 < n → ∃ (x y : ℤ) (u v : ℕ), x ≤ y ∧ u ≤ v ∧
    x * (3 * x - 2) + y * (3 * y - 2) + 3 ^ u + 3 ^ v = (n : ℤ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 < n → ∃ (x y : ℤ) (u v : ℕ), x ≤ y ∧ u ≤ v ∧
    x * (3 * x - 2) + y * (3 * y - 2) + 3 ^ u + 3 ^ v = (n : ℤ)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a303428_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a303428_c2_R1
