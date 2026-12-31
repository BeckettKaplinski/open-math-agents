-- corrects: oeis-a195350
import Mathlib

/-!
# OEIS A195350 的修订恒等式

Gregory Gerard Wojnar 在 https://oeis.org/A195350 中提出了四个数列之间的关系。
本版采用 Qiyuan Gu 于 2026-09-18 在 https://oeis.org/A303647 更正的下标。
令该条目的参数为 k，取 n = k + 2，则 k > 2 等价于 n ≥ 5，
而 A195339 的下标 k - 3 等于 n - 5。参见社区评审 #121465。

同一恒等式也见 https://lefttosolve.com/p/oeis-a303647 。这里保留 A195350 和
A195339 的有理生成函数，直接在 ℚ 上的形式幂级数环中取系数。
https://oeis.org/A301483 和 A303647 的首项下标均为 1，补入的第 0 项不参与命题。
数列来源为 OEIS Foundation（CC BY-SA 4.0）。
-/

namespace OMA.S_oeis_a195350_c2

open PowerSeries

/-- A195350，从常数项开始编号。 -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((1 - 3 * X - X ^ 2) * (1 - 4 * X + 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧)⁻¹)

/-- https://oeis.org/A195339 的生成函数系数。 -/
noncomputable def a195339 (n : ℕ) : ℚ :=
  coeff n ((1 - 4 * X + 2 * X ^ 3 + X ^ 4 : ℚ⟦X⟧)⁻¹)

/-- A301483，逐次向下取整。 -/
noncomputable def a301483 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => ⌊(a301483 (n + 1) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1)⌋

/-- A303647，每步先加 1 再向上取整。 -/
noncomputable def a303647 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => ⌈(a303647 (n + 1) : ℝ) / ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1) + 1⌉

/-- 在四个数列下标都有定义的全部范围内成立的修订公式。 -/
theorem main :
    ∀ n : ℕ, 5 ≤ n → a n = (a301483 n : ℚ) - (a303647 (n - 2) : ℚ) + a195339 (n - 5) := by
  sorry

end OMA.S_oeis_a195350_c2
