-- corrects: oeis-a100665
import Mathlib

/-!
OEIS A100665, Gerald McGarvey's general recurrence.
The inner terms in the rooted recurrence use the transformed sequence h.
We characterize h by its initial values and recurrence. For Fibonacci,
m = k = x = 2 and all coefficients and exponents are one, giving h = √F
before rounding. The first recurrence index k allows both the parenthetical
count of m - 1 ones (k = m) and the displayed g(m) = 1 (k = m + 1).

https://oeis.org/A100665
https://github.com/lefttosolve2/open-math-agents/issues/183285
-/

namespace OMA.S_oeis_a100665_c2

theorem main :
    ∀ (m k : ℕ), 0 < m → m ≤ k → ∀ (b c : Fin m → ℝ) (g : ℕ → ℝ),
    (∀ i, 0 < b i) → (∀ i, 0 < c i) →
    g 0 = 0 → (∀ j, 1 ≤ j → j < k → g j = 1) →
    (∀ n, k ≤ n → g n = ∑ i, b i * g (n - (i.val + 1)) ^ c i) →
    ∀ (x : ℝ), 0 < x → ∀ h : ℕ → ℝ,
      (h 0 = 0 ∧ (∀ j, 1 ≤ j → j < k → h j = 1) ∧
        (∀ n, k ≤ n → h n =
          (∑ i, b i * (h (n - (i.val + 1)) ^ c i) ^ x) ^ (1 / x))) ↔
      h = fun n => g n ^ (1 / x) := by sorry

end OMA.S_oeis_a100665_c2
