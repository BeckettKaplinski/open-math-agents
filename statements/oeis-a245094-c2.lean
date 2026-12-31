-- corrects: oeis-a245094
import Mathlib

/-!
# OEIS A245094 的 60° Pythagoras 树

原题及前七代图见 https://oeis.org/A245094 和 https://oeis.org/A245094/a245094.pdf 。
采用 Kival Ngaokrajang 的几何构造。每个正方形在前边上立一个单位等边三角形，
再沿另外两边各立一个正方形。同代重合只计一次，已经覆盖的正方形不再计入。

用蜂窝格的边给正方形编号。把每个三角形缩记成中心，把夹在两个三角形之间的
正方形记成连接这两个中心的边。具体地，以相邻中心距 1 + √3/3 为长度单位，
取互成 120° 的三个单位向量 u₀,u₁,u₂。令 A(x,y) = x(u₁-u₀) + y(u₂-u₀)，
B(x,y) = A(x,y) + u₀。故 A(x,y) 的三个邻点恰为 B(x,y), B(x+1,y), B(x,y+1)。
边的中点是正方形中心，边的方向是其前边法向。这样每次从入边转到另两边
正好是向左或向右转 60°。这是 (3,4,6,4) 铺砌的坐标模型，每个蜂窝面中心
留下一个正六边形，每个角点依次邻接三角形、正方形、六边形、正方形。

根方格从 B(0,0) 指向 A(0,0)。第 n 代方格的前端在偶数代是 A 端，
奇数代是 B 端。沿前端三角形的另两边构造子方格，统一用 A 端编号来判重。
-/

namespace OMA.S_oeis_a245094_c2

open PowerSeries

abbrev Coord := ℤ × ℤ
abbrev Square := Coord × Fin 3

/-- 方格以 A 端坐标和方向编号。 -/
def root : Square := ((0, 0), 0)

/-- t = 1 从 A 端换到 B 端，t = -1 从 B 端换到 A 端，方向编号保持不变。 -/
def crossEdge (t : ℤ) (e : Square) : Square :=
  ((e.1.1 + (if e.2 = 1 then t else 0), e.1.2 + (if e.2 = 2 then t else 0)), e.2)

/-- 方格的前端三角形。 -/
def front (n : ℕ) (e : Square) : Coord :=
  if n % 2 = 0 then e.1 else (crossEdge 1 e).1

/-- 在前端沿另外两条边生成子方格，把 B 端给出的方格换回 A 端编号。 -/
def children (n : ℕ) (e : Square) : Finset Square :=
  (Finset.univ.erase e.2).image fun d =>
    if n % 2 = 0 then (front n e, d) else crossEdge (-1) (front n e, d)

/-- 第一分量是截至本代的全部方格，第二分量是本代新生方格。
有限集并消去同代重复，差集消去与先前各代的重叠。 -/
def tree : ℕ → Finset Square × Finset Square
  | 0 => ({root}, {root})
  | n + 1 =>
    let prev := tree n
    let fresh := prev.2.biUnion (children n) \ prev.1
    (prev.1 ∪ fresh, fresh)

def a (n : ℕ) : ℕ := (tree n).2.card

/-- Barker 的闭式、递推、母函数，Friedlich 的奇偶公式，以及 Lang 的极限铺砌覆盖性。 -/
theorem main :
    (∀ n : ℕ, 5 < n → (a n : ℚ) = 3 * ((-1) ^ n + 6 * n - 5) / 4) ∧
    (∀ n : ℕ, 8 < n → (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 3)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X + 1)) =
      2 * X ^ 8 - 4 * X ^ 7 - X ^ 6 + 3 * X ^ 5 + 3 * X ^ 4 + 3 * X ^ 3 + X ^ 2 + X + 1 ∧
    (∀ m : ℕ, 3 ≤ m → a (2 * m) = 3 * (3 * m - 1) ∧ a (2 * m + 1) = 9 * m) ∧
    (∀ e : Square, ∃! n : ℕ, e ∈ (tree n).2) := by sorry

end OMA.S_oeis_a245094_c2
