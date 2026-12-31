-- corrects: oeis-a329662
import Mathlib

/-!
# OEIS A329662 中首次出现位置的单调性与增长率

原题见 https://oeis.org/A329662 和 https://oeis.org/A331410 。
本版保留原猜想的两部分，将 `a(n) ~= sqrt(5) * a(n-1)` 理解为渐近等价，
即相邻项的比值趋于 √5。A329662 从 0 开始编号，A331410 从 1 开始编号。
-/

namespace OMA.S_oeis_a329662_c2

/-- 对 k > 1，取其最大素因子 p，执行 k ↦ k + k / p。 -/
def step (k : ℕ) : ℕ := k + k / (k.primeFactors.sup id)

/-- A331410 在位置 k 取值 n，表示第 n 步首次到达 2 的幂，包括 1 = 2^0。 -/
def A331410 (k n : ℕ) : Prop :=
  IsLeast {i : ℕ | ∃ m : ℕ, step^[i] k = 2 ^ m} n

/-- A329662(n) 是 A331410 中 n 首次出现的正整数位置。 -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ A331410 k n}

theorem main :
    (∀ n : ℕ, a n < a (n + 1)) ∧
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ))
      Filter.atTop (nhds (Real.sqrt 5)) := by sorry

end OMA.S_oeis_a329662_c2
