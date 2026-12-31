-- corrects: oeis-a195205
import Mathlib

/-!
# A195205 行多项式的 Stieltjes 连分式

原题见 https://oeis.org/A195205 中 Peter Bala 于 2024 年 12 月 12 日提出的猜想。
沿用 @max-otc 的行多项式递推和逐系数稳定的表述。

多项式变量 x 与普通生成函数的变量 z 相互独立。用 PowerSeries.C
将 c m 嵌入 z 的常数项，故各层分子依次为 3xz、2z、3(x+1)z、4z、…。
-/

namespace OMA.S_oeis_a195205_c2

open Polynomial

noncomputable def P : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => X * (P n + 2 * (P n).comp (X + 1))

noncomputable def c (m : ℕ) : Polynomial ℤ :=
  if m % 2 = 0 then 3 * (X + Polynomial.C ((m / 2 : ℕ) : ℤ))
  else Polynomial.C ((m + 1 : ℕ) : ℤ)

/-- 从下标 m 开始取 N 层，末尾接 1。-/
noncomputable def cf : ℕ → ℕ → PowerSeries (Polynomial ℤ)
  | 0, _ => 1
  | N + 1, m =>
      PowerSeries.invOfUnit (1 - (PowerSeries.C (c m) * PowerSeries.X) * cf N (m + 1)) 1

theorem main : ∀ n : ℕ, ∃ N0 : ℕ, ∀ N ≥ N0, PowerSeries.coeff n (cf N 0) = P n := by
  sorry

end OMA.S_oeis_a195205_c2
