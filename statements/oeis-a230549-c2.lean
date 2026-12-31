-- corrects: oeis-a230549
import Mathlib

/-!
# OEIS A230549 的生成函数猜想

依据 Kival Ngaokrajang 的原图 https://oeis.org/A230549/a230549.pdf
及 https://oeis.org/A230548 的禁止旋转规则。以左上角为原点，坐标依次为列和行，
向右、向下递增。图中 6c4a 的上排占两枚硬币，中、下排各占左侧一枚，
并占据这六枚硬币围成的两个空隙。空隙用其左上方硬币的坐标标记。
图案可以沿边界接触，但不能共用硬币或空隙。外接矩形可以交叠。

对所有合法装填取剩余硬币数的最小值。每个图案占四枚硬币，因此这等价于
最大化图案数。序列从 n = 2 开始。Ralf Stephan 猜想的分母常数项为 1，
故在整数形式幂级数环中以乘去分母后的等式表述。
-/

namespace OMA.S_oeis_a230549_c2

open PowerSeries

/-- 以 p 为左上角的双心图案所占的硬币。 -/
def coins (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {p, (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1, p.2 + 2)}

/-- 同一图案所占的两个空隙。 -/
def voids (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  {p, (p.1, p.2 + 1)}

/-- 所有图案都是固定朝向的平移，完整落在方阵内且两两不重叠。 -/
def IsPacking (n : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ s, p.1 + 1 < n ∧ p.2 + 2 < n) ∧
  (∀ p ∈ s, ∀ q ∈ s, p ≠ q →
    Disjoint (coins p) (coins q) ∧ Disjoint (voids p) (voids q))

/-- 空装填总是合法，故可行的剩余数构成非空自然数集。 -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ s : Finset (ℕ × ℕ), IsPacking n s ∧ k = n ^ 2 - (s.biUnion coins).card}

theorem main : (PowerSeries.mk fun n => if 2 ≤ n then (a n : ℤ) else 0) *
      ((1 + X ^ 3) * (1 - X ^ 3) ^ 2 * (1 - X ^ 2) : PowerSeries ℤ) =
    X ^ 2 * (-3 * X ^ 10 - 4 * X ^ 8 + 3 * X ^ 7 + 8 * X ^ 6 + 4 * X ^ 5 - X ^ 4 + 4 * X ^ 3
      + 4 * X ^ 2 + 5 * X + 4) := by sorry

end OMA.S_oeis_a230549_c2
