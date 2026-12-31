import OMAStatements.S_oeis_a247604
import Mathlib

/-!
# Reduction oeis-a247604.R1

`H1` is the range `5 ≤ n ≤ 16`, checked by computation in its proof file (least witnesses
`m = 18, 11, 360, 251, 168, 36, 6, 285, 1185, 792, 29, 11`). `H2` is the open tail `n > 16`;
no `m < 3000` works for `n = 17`.
-/

namespace OMA.R_oeis_a247604_R1

/-- The range `5 ≤ n ≤ 16`. -/
def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 16 → ∃ m : ℕ, 0 < m ∧
  Nat.primeCounting (m * n) = ArithmeticFunction.sigma 1 (m + n)

/-- The open tail `n > 16`. -/
def H2 : Prop := ∀ n : ℕ, 16 < n → ∃ m : ℕ, 0 < m ∧
  Nat.primeCounting (m * n) = ArithmeticFunction.sigma 1 (m + n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247604.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 16 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a247604_R1
