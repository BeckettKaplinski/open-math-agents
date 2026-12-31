-- corrects: oeis-a234521
import Mathlib

/-!
# OEIS A234521 and highly abundant numbers

Source: https://oeis.org/A234521
A234519 orders positive integers by decreasing values of the nth root of σ(n).
A record exceeds every earlier integer, with strict score comparisons as in the
parent statement. The conjectured inclusion of A002093 is restricted to n ≥ 4
to exclude the two exceptions 1 and 3 visible in the published sequences.
-/

namespace OMA.S_oeis_a234521_c2

noncomputable def k (n : ℕ) : ℝ :=
  (ArithmeticFunction.sigma 1 n : ℝ) ^ ((1 : ℝ) / n)

def IsTerm (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → k n < k m → m < n

def HighlyAbundant (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n →
    ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n

theorem main : ∀ n : ℕ, 4 ≤ n → HighlyAbundant n → IsTerm n := by sorry

end OMA.S_oeis_a234521_c2
