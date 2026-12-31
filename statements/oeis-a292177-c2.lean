-- corrects: oeis-a292177
import Mathlib

/-!
# OEIS A292177 在奇素数处的系数

来源 https://oeis.org/A292177 （P. D. Hanna）

用有理系数形式 Laurent 级数表示生成函数。这里 `single e c` 表示单项式
`c x^e`，幂指数是整数。按系数取形式极限，先让有限指标集遍历整个 ℤ，
再让 K 趋于无穷。结论要求在每个奇素数次上，双边和的系数最终恒为零。
-/

namespace OMA.S_oeis_a292177_c2

open Filter HahnSeries

noncomputable def summand (K : ℕ) (n : ℤ) : HahnSeries ℤ ℚ :=
  single (n - K) 1 *
    (1 - single n 1 + single (n + K) ((n : ℚ) * (n + 1 : ℚ) / 6)) ^ n

theorem main : ∀ p : ℕ, p.Prime → Odd p →
    ∀ᶠ K : ℕ in atTop, ∀ᶠ s : Finset ℤ in atTop,
      (∑ n ∈ s, summand K n).coeff (p : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a292177_c2
