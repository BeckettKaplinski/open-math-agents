-- corrects: arxiv-2605.04214
import Mathlib

namespace OMA.S_arxiv_2605_04214_c2

/-!
Bagiński、Gromadzki、Hidalgo，arXiv:2605.04214，第 2 节及猜想 4.10。
https://arxiv.org/html/2605.04214

按引理 2.1 和推论 2.3，用 Fuchsian 群的满同态描述忠实的保形作用。
商曲面的亏格为 h，分支阶取像 x i 的实际阶，因此核无挠。
生成条件保证满射，长关系按给定顺序相乘。每个非单位元都与某个
分支生成元的幂共轭，故有不动点。最后一式为 Riemann–Hurwitz 公式。

修订版在抽象载体 G 上量化群结构。所有乘积、逆元、幂和元素阶均使用
同一个群结构，Fin 仅用于给生成元编号。
-/

/-- 亏格 g 的紧 Riemann 曲面上存在阶为 n 的 gpnf 保形作用。 -/
def admitsPurelyNonFreeAction (g n : ℕ) : Prop :=
  2 ≤ g ∧
  ∃ (G : Type) (_ : Group G) (_ : Fintype G),
    Fintype.card G = n ∧
    ∃ (h r : ℕ) (a b : Fin h → G) (x : Fin r → G),
      (∀ i, 1 < orderOf (x i)) ∧
      Subgroup.closure (Set.range x ∪ Set.range a ∪ Set.range b) = ⊤ ∧
      (List.ofFn x).prod *
        (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod = 1 ∧
      (∀ t : G, t ≠ 1 → ∃ (i : Fin r) (y : G) (k : ℕ),
        t = y * x i ^ k * y⁻¹) ∧
      2 * (g : ℚ) - 2 = (n : ℚ) *
        (2 * (h : ℚ) - 2 + ∑ i : Fin r, (1 - 1 / (orderOf (x i) : ℚ)))

/-- 猜想 4.10 断言有无穷多个奇亏格 g ≥ 3 使得最大作用阶为 4g。 -/
theorem main :
    Set.Infinite {g : ℕ | 3 ≤ g ∧ Odd g ∧
      IsGreatest {n : ℕ | admitsPurelyNonFreeAction g n} (4 * g)} := by
  sorry

end OMA.S_arxiv_2605_04214_c2
