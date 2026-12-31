-- corrects: oeis-a357314
import Mathlib

/-!
# OEIS A357314 的两项猜想

原题由 Gleb Ivanov 提出，见 https://oeis.org/A357314 。
沿用 Left to Solve 的 oeis-a357314 中的数列定义（Sudharsan Rajendiran），
补入十进制拼接与 https://oeis.org/A305393 的逐位相等命题。

采用 A305393 词条所列的已证表示 TTW(1,2,1)。Dekking、Shallit 和 Sloane 的
《Queens in exile: non-attacking queens on infinite chess boards》
（https://arxiv.org/abs/1907.09120 ）将从下标 0 开始的差分序列写成 Θ(1,2,1)。
A305393 从下标 1 开始，去掉 Θ 的首项后恰为按 1、2、1 编码的三元 Tribonacci 词。

下文列表从 0 编号。对每个位置 i，第二个合取项要求两列有限前缀从第 i 阶起，
在该位置都有同一个数字 d，即 A305393(i+1)。这也显式保证了每一位都存在。
-/

namespace OMA.S_oeis_a357314_c2

/-- 十进制数字，最高位在前。 -/
def dstr (x : ℕ) : List ℕ := (Nat.digits 10 x).reverse

/-- 按给定顺序拼接十进制表示。 -/
def concat (l : List ℕ) : List ℕ := l.flatMap dstr

/-- 新数严格超过末项，且追加后整个拼接串为回文。 -/
def Admissible (l : List ℕ) (k : ℕ) : Prop :=
  l.getLastD 0 < k ∧ (concat (l ++ [k])).reverse = concat (l ++ [k])

/-- 前 m+1 项。Nat.nth 从 0 编号，故下标 1 选出第二小的合格整数。 -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => terms m ++ [Nat.nth (Admissible (terms m)) 1]

/-- A357314 的第 n 项，n ≥ 1。 -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

/-- A000073 的 Tribonacci 数。 -/
def trib : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | n + 3 => trib (n + 2) + trib (n + 1) + trib n

/-- https://oeis.org/A080843 中定义三元 Tribonacci 词的有限词 S(n)。 -/
def triWord : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 0, 2]
  | n + 3 => triWord (n + 2) ++ triWord (n + 1) ++ triWord n

/-- A305393 的嵌套前缀，分别把字母 0、1、2 编码为 1、2、1。 -/
def a305393Block (n : ℕ) : List ℕ :=
  (triWord n).map fun x => if x = 1 then 2 else 1

theorem main :
    (∀ n : ℕ, 1 ≤ n → (Nat.digits 10 (a n)).length = trib (n + 2)) ∧
    (∀ i : ℕ, ∃ d : ℕ,
      (∀ n : ℕ, i ≤ n → (a305393Block n)[i]? = some d) ∧
      (∀ m : ℕ, i ≤ m → (concat (terms m))[i]? = some d)) := by
  sorry

end OMA.S_oeis_a357314_c2
