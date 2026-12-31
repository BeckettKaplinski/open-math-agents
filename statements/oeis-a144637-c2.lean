-- corrects: oeis-a144637
import Mathlib

/-!
# OEIS A144637 — Peter Bala's integrality and parity conjectures

The series B reverts x + x²/2! + x³/3!, and A = B²/2 is the exponential
generating function of column 2 of A144633. Thus a(n) = n! [xⁿ] A.
The coefficient 6ⁿ [xⁿ] A / 18 of A(6x)/18 is conjecturally an integer,
odd precisely at powers of two starting with 2.
Source https://oeis.org/A144637
-/

namespace OMA.S_oeis_a144637_c2

open PowerSeries

theorem main : ∀ B A : ℚ⟦X⟧, constantCoeff B = 0 →
    B ^ 3 + 3 * B ^ 2 + 6 * B = 6 * X → 2 * A = B ^ 2 →
    ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = 6 ^ n * coeff n A / 18 ∧
      (Odd z ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k) := by
  sorry

end OMA.S_oeis_a144637_c2
