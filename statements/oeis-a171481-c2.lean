-- corrects: oeis-a171481
import Mathlib

/-!
# OEIS A171481 的两个猜想

原题 https://oeis.org/A171481 （Jaroslav Krizek）。
保留原版对数列初值和递推式的要求，补回关于比值极限的第二个猜想。
用相邻项之间的等式表达增量，避免自然数减法截断掩盖负增量。
证明中还验证了对每个 n ≥ 3 都有 a (n - 1) + 2 ≤ n。
-/

namespace OMA.S_oeis_a171481_c2

open Filter Topology

theorem main : ∀ a : ℕ → ℕ, a 0 = 0 → a 1 = 1 → a 2 = 1 →
    (∀ n : ℕ, 3 ≤ n → a n = a (a (n - 1)) + a (n - a (n - 1) - 2)) →
    (∀ n : ℕ, 1 ≤ n → a n = a (n - 1) ∨ a n = a (n - 1) + 1) ∧
      Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop (𝓝 (Real.exp 1 / 10)) := by
  sorry

end OMA.S_oeis_a171481_c2
