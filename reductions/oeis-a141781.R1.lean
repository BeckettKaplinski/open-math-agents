import OMAStatements.S_oeis_a141781

/-!
# Certified Determinant Numerators `A120292(1..3) = 2, 1, 1` Discharging `1 ≤ n ≤ 3` (oeis-a141781)

Evaluates the `1 × 1`, `2 × 2`, and `3 × 3` prime-ratio matrix determinants (`2 / 3`, `-1 / 2`,
`1 / 6`), proving `A120292 1 = 2`, `A120292 2 = 1`, and `A120292 3 = 1`, unconditionally
discharging `1 ≤ n ≤ 3` (none is composite) and reducing `oeis-a141781` strictly to `4 ≤ n`.
-/

namespace OMA.R_oeis_a141781_R1

open OMA.S_oeis_a141781

/-- Exact values `A120292 1..3 = 2, 1, 1` and unconditional discharge of `1 ≤ n ≤ 3`. -/
def H1 : Prop :=
  A120292 1 = 2 ∧ A120292 2 = 1 ∧ A120292 3 = 1 ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → 1 < A120292 n → ¬ (A120292 n).Prime →
    ArithmeticFunction.cardFactors (A120292 n) = 2

/-- Semiprime property of composite terms `A120292 n` restricted strictly to `4 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → 1 < A120292 n → ¬ (A120292 n).Prime →
    ArithmeticFunction.cardFactors (A120292 n) = 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a141781.main := by
  rintro ⟨_, _, _, h1⟩ h2 n hn1 hgt1 hnpr
  by_cases hle3 : n ≤ 3
  · exact h1 n hn1 hle3 hgt1 hnpr
  · exact h2 n (by omega) hgt1 hnpr

end OMA.R_oeis_a141781_R1
