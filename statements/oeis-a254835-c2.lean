-- corrects: oeis-a254835
import Mathlib

namespace OMA.S_oeis_a254835_c2

open PowerSeries

/-!
依据 OEIS A254835 中 Kival Ngaokrajang 的两张图
https://oeis.org/A254835/a254835.pdf 和 https://oeis.org/A254835/a254835_2.pdf 。
每轮数当轮新画的不同正九边形。第一幅图中红色种子上方的两个绿色九边形构成第一轮。
采用图示的同步扩张约定，同轮可相交，新图形不得切入已有各轮的内部，允许共边。
第 17 轮图中有 68 对镜像位置，另有一个紧贴种子背面的轴上位置，共 137 个，
与数表列出的 136 个有出入。
这里用几何构造定义序列，保留 Barker 给出的递推起点和生成函数原式。
-/

/-- 方向角以 π/9 为单位，取两相邻共边九边形的中心距为 1。 -/
noncomputable def direction (k : ℤ) : ℝ × ℝ :=
  (Real.cos (k * Real.pi / 9), Real.sin (k * Real.pi / 9))

/-- heading 记录从父中心到本中心的方向。种子的前进方向取正横轴。 -/
structure Tile where
  center : ℝ × ℝ
  heading : ℤ

/-- 内切圆半径为 1/2。九条边的外法向依次相差 2π/9，第五条指向父中心。 -/
noncomputable def tileInterior (t : Tile) : Set (ℝ × ℝ) :=
  {p | ∀ j : Fin 9,
    let v := direction (t.heading + 1 + 2 * (j.val : ℤ))
    (p.1 - t.center.1) * v.1 + (p.2 - t.center.2) * v.2 < 1 / 2}

open Classical in
/-- 沿入边正对的两条连续边向外各接一个全等的正九边形。 -/
noncomputable def children (t : Tile) : Finset Tile :=
  let left := t.heading + 1
  let right := t.heading - 1
  {⟨t.center + direction left, left⟩, ⟨t.center + direction right, right⟩}

structure Stage where
  front : Finset Tile
  occupied : Set (ℝ × ℝ)

open Classical in
/-- 候选图形同时与旧图形比较。若同一位置有多个入射方向，均保留供下轮使用。 -/
noncomputable def advance (s : Stage) : Stage :=
  let fresh := (s.front.biUnion children).filter fun t =>
    Disjoint (tileInterior t) s.occupied
  ⟨fresh, s.occupied ∪ ⋃ t ∈ fresh, tileInterior t⟩

noncomputable def expansion : ℕ → Stage
  | 0 =>
    let seed : Tile := ⟨(0, 0), 0⟩
    ⟨{seed}, tileInterior seed⟩
  | n + 1 => advance (expansion n)

/-- 同轮方向的奇偶性相同，故同心即重合。OEIS 从 1 开始，生成函数常数项为零。 -/
noncomputable def nonagons : ℕ → ℤ
  | 0 => 0
  | n + 1 => ((expansion (n + 1)).front.image Tile.center).card

/-- Barker 所列分子中提出 −X 后的多项式。 -/
noncomputable def numerator : PowerSeries ℤ :=
  C 2 * X^33 - C 4 * X^32 + C 4 * X^31 - C 6 * X^30 + C 4 * X^29 +
  C 2 * X^26 - C 4 * X^25 + C 4 * X^24 - C 4 * X^23 + C 2 * X^22 -
  C 2 * X^20 - C 4 * X^19 + C 8 * X^18 - C 2 * X^17 + C 8 * X^16 +
  C 2 * X^15 - C 2 * X^14 - C 2 * X^13 - C 2 * X^12 - C 2 * X^11 -
  C 2 * X^10 - C 2 * X^9 - C 2 * X^8 - C 2 * X^7 - C 2 * X^6 -
  C 2 * X^5 - C 2 * X^4 - X^3 - C 3 * X^2 - C 2

theorem main :
    (∀ n : ℕ, 21 < n →
      nonagons n = 2 * nonagons (n - 1) - 2 * nonagons (n - 2) +
        2 * nonagons (n - 3) - nonagons (n - 4)) ∧
    (PowerSeries.mk nonagons * ((X - 1)^2 * (X^2 + 1)) = -X * numerator) := by
  sorry

end OMA.S_oeis_a254835_c2
