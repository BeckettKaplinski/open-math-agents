-- corrects: oeis-a230370
import Mathlib

/-!
# A230370 的 3c3s 硬币堆与 Stephan 的生成函数猜想

依据 https://oeis.org/A230370 及 Kival Ngaokrajang 的原图
https://oeis.org/A230370/a230370.pdf 。从顶点开始，行、列均从零编号。
第 r 行的硬币列为 0 到 r。相邻两行间的有界空隙恰好对应两种单位三角形。

尖朝上的三角形由 (r,c)、(r+1,c)、(r+1,c+1) 围成。
图中的 3c3s 每隔一行从第零列起每隔一列放置一个，覆盖这三枚硬币
及其中间的空隙。偶数行的偶数列作为顶点，保证各组硬币互不重叠。
尖朝下的三角形由 (r,c)、(r,c+1)、(r+1,c+1) 围成，全部保留。

原图在 n = 7 和 8 分别标出 30 和 39，与条目 DATA 有出入。
这里直接数图中未覆盖的空隙。序列从 1 开始，空堆的常数项为零。
-/

namespace OMA.S_oeis_a230370_c2

open PowerSeries Finset

/-- 第 r 行与下一行之间，未被 3c3s 填入的朝上空隙的顶点列。 -/
def openUp (r : ℕ) : Finset ℕ :=
  (range (r + 1)).filter fun c => ¬ (r % 2 = 0 ∧ c % 2 = 0)

/-- 朝下空隙以上方两枚硬币中左边一枚的列号标记。 -/
def down (r : ℕ) : Finset ℕ := range r

/-- 底边有 n 枚硬币的完整三角形中，逐层统计两种剩余空隙。 -/
def a (n : ℕ) : ℤ :=
  ∑ r ∈ range (n - 1), ((openUp r).card + (down r).card : ℕ)

theorem main :
    PowerSeries.mk a * ((1 - X) * (1 - X ^ 2) ^ 2) =
      X ^ 3 * (11 * X ^ 8 - 5 * X ^ 7 - 21 * X ^ 6 + 6 * X ^ 5 + 9 * X ^ 4 + X ^ 2 + 3 * X + 3) := by
  sorry

end OMA.S_oeis_a230370_c2
