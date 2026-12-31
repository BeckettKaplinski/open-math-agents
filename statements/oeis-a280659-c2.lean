-- corrects: oeis-a280659
import Mathlib

/-!
# OEIS A280659（Rémy Sigrist，2017）

原题 https://oeis.org/A280659 。沿用 @Ciphore 的前缀定义，并补全原猜想的渐近结论。

从 1 开始，每步取尚未使用的最小正整数，使其与前一项之和至少有五个不同
素因子。任一有限前缀都能延伸，因为对末项 x 和充分大的 t，可取 2310t − x，
此时和是 2、3、5、7、11 的公倍数。因此逐步取最小值给出字典序最早的序列。

下标从 1 开始，a 0 是空前缀的占位值。猜想断言该序列是正整数的一个排列，
且 a(n) / n 在实数中趋于 1。
-/

namespace OMA.S_oeis_a280659_c2

noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => pre (n + 1) ++
      [sInf {k : ℕ | 1 ≤ k ∧ k ∉ pre (n + 1) ∧
        5 ≤ ((pre (n + 1)).getLastD 0 + k).primeFactors.card}]

noncomputable def a (n : ℕ) : ℕ := (pre n).getLastD 0

theorem main :
    (∀ n : ℕ, 1 ≤ n → 1 ≤ a n) ∧
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → a i = a j → i = j) ∧
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a280659_c2
