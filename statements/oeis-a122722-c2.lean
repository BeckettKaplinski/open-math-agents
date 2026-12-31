-- corrects: oeis-a122722
import Mathlib

/-!
# OEIS A122722 的两个猜想

按 https://oeis.org/A122722 中 Hadjicostas 于 2019 年 9 月 12 日给出的公式，
第一式保留印出的 n(n+1)/2。A273464 按放置的菱形数编号，其示例中每行
最右非零列实际为 n(n-1)/2。第二式独立于这个下标问题。

采用单形乘积的标准二分图判据（De Loera、Rambau、Santos，
Triangulations，第 6.2 节）。顶点 (i,j) 对应完全二分图 K_{3,n} 的边。
满维单形对应生成树，归一化体积为 1。两个单形恰在公共面相交等价于
不存在交替回路。因而满足此条件的 (n+1) 选 2 个不同满维单形覆盖整个乘积，
该数即乘积的归一化体积。保留全部顶点标号。
-/

namespace OMA.S_oeis_a122722_c2

/-- 三行分别记录单形中各行顶点的列标。 -/
abbrev Cell (n : ℕ) := Fin 3 → Finset (Fin n)

/-- 每列都出现，且三个行顶点通过共享列相连。连通图有 n+3 个顶点，
故边数为 n+2 恰好给出生成树。 -/
def IsTree {n : ℕ} (T : Cell n) : Prop :=
  T 0 ∪ T 1 ∪ T 2 = Finset.univ ∧
  (T 0).card + (T 1).card + (T 2).card = n + 2 ∧
  ((T 0 ∩ T 1 ≠ ∅ ∧ T 1 ∩ T 2 ≠ ∅) ∨
   (T 1 ∩ T 2 ≠ ∅ ∧ T 2 ∩ T 0 ≠ ∅) ∨
   (T 2 ∩ T 0 ≠ ∅ ∧ T 0 ∩ T 1 ≠ ∅))

/-- 交替回路沿行 i 到行 j 的一步使用一列，先走 T 的边再走 U 的边。 -/
def stepCols {n : ℕ} (T U : Cell n) (i j : Fin 3) : Finset (Fin n) :=
  T i ∩ U j

def circuit4 {n : ℕ} (T U : Cell n) (i j : Fin 3) : Prop :=
  ∃ a ∈ stepCols T U i j, ∃ b ∈ stepCols T U j i, a ≠ b

def circuit6 {n : ℕ} (T U : Cell n) (i j k : Fin 3) : Prop :=
  ∃ a ∈ stepCols T U i j, ∃ b ∈ stepCols T U j k, ∃ c ∈ stepCols T U k i,
    a ≠ b ∧ b ≠ c ∧ c ≠ a

/-- 只有三行，简单交替回路只可能有四条或六条边。
列出三对行及三行的两种循环顺序。 -/
def Compatible {n : ℕ} (T U : Cell n) : Prop :=
  ¬ circuit4 T U 0 1 ∧ ¬ circuit4 T U 1 2 ∧ ¬ circuit4 T U 2 0 ∧
  ¬ circuit6 T U 0 1 2 ∧ ¬ circuit6 T U 0 2 1

def IsTriangulation {n : ℕ} (S : Finset (Cell n)) : Prop :=
  S.card = (n + 1).choose 2 ∧ (∀ T ∈ S, IsTree T) ∧
    ∀ T ∈ S, ∀ U ∈ S, Compatible T U

/-- 同一高度函数使每个单形恰为下凸包的一个下表面。
乘积顶点上的仿射函数写作行势与列势之和。 -/
def IsRegular {n : ℕ} (S : Finset (Cell n)) : Prop :=
  ∃ h : Fin 3 → Fin n → ℝ, ∀ T ∈ S, ∃ (x : Fin 3 → ℝ) (y : Fin n → ℝ),
    ∀ i j, x i + y j ≤ h i j ∧ (x i + y j = h i j ↔ j ∈ T i)

/-- Δ² × Δ^(n-1) 的所有三角剖分数，n ≥ 1。 -/
noncomputable def A122722 (n : ℕ) : ℕ :=
  {S : Finset (Cell n) | IsTriangulation S}.ncard

/-- GKZ 次多面体的顶点与正则三角剖分一一对应。
A011555 的参数 d 是第二个单形的维数，故有 d+1 列。 -/
noncomputable def A011555 (d : ℕ) : ℕ :=
  {S : Finset (Cell (d + 1)) | IsTriangulation S ∧ IsRegular S}.ncard

/-- 用重心格坐标标记单位三角形。向下者坐标和为 n-2，向上者为 n-1。 -/
abbrev Pos (n : ℕ) := Fin 3 → Fin n

/-- 一个菱形由一对相邻的向下、向上单位三角形组成。 -/
def IsLozenge {n : ℕ} (p q : Pos n) : Prop :=
  (∑ i, (p i).val) + 2 = n ∧
  ∃ r : Fin 3, ∀ i, (q i).val = (p i).val + if i = r then 1 else 0

/-- 菱形不能共享单位三角形。余下的每个单位三角形自身成为一块瓦片。 -/
def IsTiling {n : ℕ} (k : ℕ) (L : Finset (Pos n × Pos n)) : Prop :=
  L.card = k ∧ (∀ e ∈ L, IsLozenge e.1 e.2) ∧
    ∀ e ∈ L, ∀ f ∈ L, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2

/-- 边长 n 的等边三角形中恰有 k 块菱形的铺法数。 -/
noncomputable def A273464 (n k : ℕ) : ℕ :=
  {L : Finset (Pos n × Pos n) | IsTiling k L}.ncard

theorem main :
    (∀ n : ℕ, 1 ≤ n → A122722 n = n.factorial * A273464 n (n * (n + 1) / 2)) ∧
    (∀ n : ℕ, 2 ≤ n → A122722 n = A011555 (n - 1)) := by sorry

end OMA.S_oeis_a122722_c2
