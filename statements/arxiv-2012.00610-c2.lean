-- corrects: arxiv-2012.00610
import Mathlib

/-!
# Primes between consecutive squares: the proposed two-sided bound

Source: C. P. Wilson, *Estimates of the bounds of `π(x)` and `π((x+1)²) - π(x²)`*,
https://arxiv.org/abs/2012.00610 (v2), abstract and Section 4:

> We also conjecture about the bounding of `π((x+1)²) - π(x²)`, as is relevant to Legendre's
> conjecture about the number of primes in the aforementioned interval such that:
> `⌊½ ((x+1)²/log(x+1) - x²/log x) - (log x)²/log(log x)⌋ ≤ π((x+1)²) - π(x²)`
> `≤ ⌊½ ((x+1)²/log(x+1) - x²/log x) + log² x log log x⌋`.

The earlier formal statement was the paper's Chebyshev-type bound for `π(x)`. This file states the
conjecture.

Reading. The source gives no range for `x`. Following the problem page, the inequalities are asked
for all sufficiently large `x`. Here `x` runs over the natural numbers. This is the weakest reading:
the same claim for all large real `x`, or for all `x`, implies it. `log` is the natural logarithm.
-/

namespace OMA.S_arxiv_2012_00610_c2

open Filter

/-- The main term `½ ((x+1)²/log(x+1) - x²/log x)`. -/
noncomputable def mainTerm (x : ℕ) : ℝ :=
  1 / 2 * (((x : ℝ) + 1) ^ 2 / Real.log ((x : ℝ) + 1) - (x : ℝ) ^ 2 / Real.log x)

/-- The conjectured bounds, for all sufficiently large `x`. -/
theorem main : ∀ᶠ x : ℕ in atTop,
    ⌊mainTerm x - Real.log x ^ 2 / Real.log (Real.log x)⌋ ≤
        (Nat.primeCounting ((x + 1) ^ 2) : ℤ) - (Nat.primeCounting (x ^ 2) : ℤ) ∧
      (Nat.primeCounting ((x + 1) ^ 2) : ℤ) - (Nat.primeCounting (x ^ 2) : ℤ) ≤
        ⌊mainTerm x + Real.log x ^ 2 * Real.log (Real.log x)⌋ := by
  sorry

end OMA.S_arxiv_2012_00610_c2
