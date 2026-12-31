-- corrects: oeis-a076635
import Mathlib

/-!
# OEIS A076635: positivity and the proposed logarithmic limit

Source: https://oeis.org/A076635 (definition, offset and comments).
The parameter starts at 2. The first listed value 5 belongs to n = 2.
The previous edition included n = 1, where the recurrence cycles.

The two assertions are eventual strict positivity and existence of a finite
real limit of the expression (b(k) - k) / log(k) printed in the comment.
The limit may depend on n. We use the natural logarithm. Its values at
k = 0 and k = 1 do not affect convergence at infinity. We make no claim
about the separate asymptotic estimate for the last nonpositive index.
-/

namespace OMA.S_oeis_a076635_c2

open Filter
open scoped Topology

/-- The first two indices are 1 and 2. Index 0 is unused. -/
noncomputable def b (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / (n : ℝ)
  | 2 => 1
  | k + 3 => |b n (k + 2)| - b n (k + 1) ^ 2

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (∃ A : ℕ, ∀ k, A < k → 0 < b n k) ∧
        ∃ L : ℝ, Tendsto (fun k : ℕ => (b n k - k) / Real.log k) atTop (𝓝 L) := by
  sorry

end OMA.S_oeis_a076635_c2
