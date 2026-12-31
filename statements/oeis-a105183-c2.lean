-- corrects: oeis-a105183
import Mathlib

/-!
# OEIS A105183 的渐近展开

Gerald McGarvey 于 2007 年 12 月 12 日给出的猜想。按从 a(0) = 2 开始的编号，
采用社区评审 #137952 指出的修正 d = c^(2^(n+2))。保留原文的全部 102 位小数
和前七个系数。后续各项共用同一个系数序列，每次截断后的余项均为末项的
小 o。k = 0 表示减去 d - 1/2 后的误差趋于零。

来源 https://oeis.org/A105183 (OEIS Foundation, CC BY-SA 4.0)
原形式化 @RoaringRagnar，修正依据 https://github.com/lefttosolve2/open-math-agents/issues/137952
-/

namespace OMA.S_oeis_a105183_c2

open Filter
open scoped Topology

def a : ℕ → ℕ
  | 0 => 2
  | n + 1 => 1 + a n * (a n + 1)

/-- 去掉原文所给小数前缀的小数点后得到的整数。 -/
def decimalDigits : ℕ :=
  1288203192684485177845610784851700404829443712770079185959554466777577486352420255603915828361833141546

/-- 原文中 d⁻¹, d⁻³, …, d⁻¹³ 的系数绝对值。 -/
noncomputable def coeff (tail : ℕ → ℝ) : ℕ → ℝ
  | 0 => 5 / 2^3
  | 1 => 65 / 2^7
  | 2 => 650 / 2^11
  | 3 => 19045 / 2^15
  | 4 => 274950 / 2^19
  | 5 => 6979050 / 2^23
  | 6 => 130292500 / 2^27
  | j + 7 => tail j

noncomputable def scale (c : ℝ) (n : ℕ) : ℝ := c ^ (2 ^ (n + 2) : ℕ)

noncomputable def truncation (tail : ℕ → ℝ) (d : ℝ) (k : ℕ) : ℝ :=
  d - 1/2 - ∑ j ∈ Finset.range k, coeff tail j / d^(2*j+1)

theorem main :
    ∃ c : ℝ, (decimalDigits : ℝ) / 10^102 ≤ c ∧ c < ((decimalDigits : ℝ) + 1) / 10^102 ∧
      ∃ tail : ℕ → ℝ, ∀ k : ℕ,
        Tendsto (fun n : ℕ =>
          ((a n : ℝ) - truncation tail (scale c n) k) * (scale c n)^(2*k-1))
          atTop (𝓝 0) := by
  sorry

end OMA.S_oeis_a105183_c2

