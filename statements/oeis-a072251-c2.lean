-- corrects: oeis-a072251
import Mathlib

/-!
OEIS A072251 (https://oeis.org/A072251).
以 Harvey P. Dale 于 2012 年给出的三阶递推独立定义序列，
证明条目标题中的恒等式。这里将等式两边乘以非零的二次幂以避免整除截断。
-/

namespace OMA.S_oeis_a072251_c2

def a : ℕ → ℤ
  | 0 => 15
  | 1 => 45
  | 2 => 117
  | n + 3 => 9 * a (n + 2) - 24 * a (n + 1) + 16 * a n

theorem main : ∀ n : ℕ, 3 * a n + 1 = (23 - 6 * (n : ℤ)) * 2 ^ (2 * n + 1) := by
  sorry

end OMA.S_oeis_a072251_c2
