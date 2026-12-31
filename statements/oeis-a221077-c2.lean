-- corrects: oeis-a221077
import Mathlib

/-!
# OEIS A221077 的模素数周期

Peter Bala 在 2022 年 6 月 1 日提出，从 n = 1 起，a(n) 模素数 p 以 p - 1 为周期。
这里的周期指平移 p - 1 后各项相等，无最小性要求。按社区评审 #115694 修正，
精确刻画唯一例外 (p, n) = (2, 1)。这包含每个奇素数从第一项起的全部同余，
也包含模 2 从第二项起的全部同余。

沿用原题的整数系数公式。指数生成函数为 ∑_{m ≥ 0} tanh(m x)^m。
设 u = exp(2x) - 1，则 tanh(x) = u / (2 + u)。对 m ≥ 1，展开得到
tanh(x)^m = ∑_{j ≥ m} (-1)^(j-m) C(j-1,m-1) u^j / 2^j。
由二项式定理，n! [x^n] u^j = 2^n j! S(n,j)，其交错和表示见下。
将 x 换成 m x 引入因子 m^n，且 m > n 时没有贡献。

https://oeis.org/A221077
https://github.com/lefttosolve2/open-math-agents/issues/115694
-/

namespace OMA.S_oeis_a221077_c2

/-- `j! * S(n, j) = Sum_{r = 0..j} (-1)^(j - r) * binomial(j, r) * r^n`. -/
def stirling2Fact (n j : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (j + 1), (-1 : ℤ) ^ (j - r) * (Nat.choose j r : ℤ) * (r : ℤ) ^ n

/-- `n! * [x^n] tanh(x)^m`. -/
def tanhPowCoeff (m n : ℕ) : ℤ :=
  if m = 0 then (if n = 0 then 1 else 0)
  else
    ∑ j ∈ Finset.Icc m n,
      (-1 : ℤ) ^ (j - m) * (Nat.choose (j - 1) (m - 1) : ℤ) * 2 ^ (n - j) * stirling2Fact n j

/-- Sequence A221077: `a(n) = Sum_{m = 0..n} m^n * (n! * [x^n] tanh(x)^m)`. -/
def a (n : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (n + 1), (m : ℤ) ^ n * tanhPowCoeff m n

theorem main :
    ∀ p n : ℕ, p.Prime → 1 ≤ n →
      (a (n + (p - 1)) ≡ a n [ZMOD p] ↔ p ≠ 2 ∨ 2 ≤ n) := by
  sorry

end OMA.S_oeis_a221077_c2
