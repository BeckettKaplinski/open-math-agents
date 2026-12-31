-- corrects: oeis-a253688
import Mathlib

/-!
# OEIS A253688 的顶点对顶点正五边形扩张

原题 https://oeis.org/A253688 ，Kival Ngaokrajang 的逐层示意图
https://oeis.org/A253688/a253688.pdf ，以及 Colin Barker 的三项猜想。

条目用图给出构造。下面明确写出采用的读图约定，特别是顶点会合和交叠的处理。
沿外圈顺序作同步扩张。相接的两个中心相距 1，共用的顶点是中点。
初始五边形选两个相邻顶点和一个孤立顶点。新五边形有一个来向时，接点是
孤立顶点，向对面的两个相邻顶点扩张。两个来向在相邻顶点会合时，只向
对面的孤立顶点扩张。两个非相邻接点封闭了凹口（图中两个星形二十边形），
不再向外发枝。图中第七层的交叠保留，陷入外圈相邻五边形严格内部的
顶点不再扩张。边界上的顶点仍然可用。

用按环序排列的连接射线记录外圈。同一位置收到两条射线时两条都记，
但只画一个五边形。只需保存相邻射线间的相对位移和方向差。沿圈累加
这些刚体变换就给出整圈的位置和朝向，差一个整体刚体运动。相邻的平行
射线各自朝对方一侧发出的两个子中心可能交换次序，须按横向位置重排。
例如图中第六层的两个凹口各有两条射线落在同一中心，第七层两侧的
重叠五边形则各有自己的中心。
这里直接迭代这些几何操作，不使用条目中 PARI 程序的差分数据。
-/

namespace OMA.S_oeis_a253688_c2

open PowerSeries

/-- 基底 1, z, z², z³ 的整数坐标，z = exp(πi/5)，每格方向角为 36°。 -/
abbrev Point := ℤ × ℤ × ℤ × ℤ

def origin : Point := (0, 0, 0, 0)

def plus (p q : Point) : Point :=
  (p.1 + q.1, p.2.1 + q.2.1, p.2.2.1 + q.2.2.1, p.2.2.2 + q.2.2.2)

def diff (p q : Point) : Point :=
  (p.1 - q.1, p.2.1 - q.2.1, p.2.2.1 - q.2.2.1, p.2.2.2 - q.2.2.2)

/-- 用 z⁴ = z³ - z² + z - 1 精确旋转。 -/
def rot : ℕ → Point → Point
  | 0, p => p
  | k + 1, (a, b, c, d) => rot k (-d, a + d, b - d, c + d)

def unitVec (k : ℕ) : Point := rot k (1, 0, 0, 0)

/-- 判断 a + b√5 > 0，异号时比较平方。 -/
def positive (a b : ℤ) : Bool :=
  if b < 0 then decide (0 < a ∧ 5 * b * b < a * a)
  else if a < 0 then decide (a * a < 5 * b * b)
  else decide (0 < a ∨ 0 < b)

/-- 4 Re(p) 的有理部分和 √5 系数。 -/
def projection (p : Point) : ℤ × ℤ :=
  (4 * p.1 + p.2.1 - p.2.2.1 + p.2.2.2, p.2.1 + p.2.2.1 - p.2.2.2)

def forward (p : Point) : Bool :=
  let v := projection p
  positive v.1 v.2

/-- 邻居中心为 q，待检顶点为 u/2。五边形的顶点方向为奇数，所以
五条边的外法向为偶数方向。严格内部由五个投影均小于内切半径判定。
将不等式两边乘 8，右边就是 4 cos(π/5) = 1 + √5。 -/
def covered (u q : Point) : Bool :=
  let v := diff u (plus q q)
  [0, 2, 4, 6, 8].all fun k =>
    let h := projection (rot k v)
    positive (1 - h.1) (1 - h.2)

/-- 一条射线的终点和方向。在局部坐标系里也表示两条射线的相对位置。 -/
abbrev Ray := Point × ℕ

def ray (k : ℕ) : Ray := (unitVec k, k)

def localFrame : Ray := (origin, 0)

/-- 将 b 写在以 a 的终点为原点、a 的方向为正实轴的坐标系中。 -/
def relative (a b : Ray) : Ray :=
  (rot (10 - a.2) (diff b.1 a.1), (b.2 + 10 - a.2) % 10)

/-- 平行且在同一横排，间距严格小于两子中心的横向距离 2 sin(π/5)。 -/
def crosses (g : Ray) : Bool :=
  let width := diff (unitVec 1) (unitVec 9)
  g.2 == 0 && projection g.1 == (0, 0) &&
    forward (rot 9 g.1) && forward (rot 9 (diff width g.1))

/-- 当前来向取 0。p 是前一段相对变换，g 是后一段。会合交给第一条
来向处理。单个来向的接点在方向 5，隔开的顶点对为 9 和 1。
若同一终点的两个来向之差为 -2（模 10 即 8），则接点为 5 和 3，
孤立顶点为 9。交叉时交换相邻两条子射线的输出位置，保持外圈次序。 -/
def children (p g : Ray) : List Ray :=
  if p.1 == origin then []
  else if g.1 == origin then
    if g.2 == 8 then [ray 9] else []
  else
    let back := relative p localFrame
    let left := if crosses p then (plus back.1 (unitVec 1), 1) else ray 9
    let right := if crosses g then (plus g.1 (unitVec 9), 9) else ray 1
    let exposed := fun k => !(covered (unitVec k) back.1 || covered (unitVec k) g.1)
    (if exposed 9 then [left] else []) ++ (if exposed 1 then [right] else [])

/-- 游标保存前一段变换及最近输出的子射线，后者用当前坐标系表示。 -/
abbrev Cursor := Ray × Ray

def advance (s : Cursor) (g : Ray) : Cursor × List Ray :=
  match children s.1 g with
  | [] => ((g, relative g s.2), [])
  | [u] => ((g, relative g u), [relative s.2 u])
  | u :: v :: _ => ((g, relative g v), [relative s.2 u, relative u v])

def sweep : Cursor → List Ray → Cursor × List Ray
  | s, [] => (s, [])
  | s, g :: gs =>
    let t := advance s g
    let r := sweep t.1 gs
    (r.1, t.2 ++ r.2)

/-- 选同一中心发出的相邻两条射线作环序起点，仅循环移位。 -/
def align (w : List Ray) : List Ray :=
  let other := fun g => g != relative (ray 9) (ray 1)
  w.dropWhile other ++ w.takeWhile other

/-- 第一遍从空游标出发，只取末尾的前驱信息。第一条射线先略过，
后续任意一次输出即刷新游标。第二遍带着正确的前驱记录一整圈。 -/
def expand (w : List Ray) : List Ray :=
  let s := (sweep (localFrame, localFrame) w).1
  align (sweep s w).2

/-- 第 2 层的三条射线在方向 9、1、5。之后逐层作顶点对顶点扩张。 -/
def front : ℕ → List Ray
  | 0 => [relative (ray 9) (ray 1), relative (ray 1) (ray 5), relative (ray 5) (ray 9)]
  | n + 1 => expand (front n)

/-- 两个连续终点相同的情形只算一次。 -/
def count : List Ray → ℕ
  | [] => 0
  | g :: gs => (if g.1 == origin then 0 else 1) + count gs

/-- 迭代 n 次的总数，从单个五边形开始。第 0 项是生成函数的零常数项。 -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => a (n + 1) + count (front n)

theorem main :
    (∀ n : ℕ, 5 < n → 4 * (a n : ℤ) = 53 - (-1) ^ n - 38 * n + 12 * n ^ 2) ∧
    (∀ n : ℕ, 9 < n → (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1)) =
      -(X * (2 * X ^ 8 - 2 * X ^ 7 - 2 * X ^ 6 + 2 * X ^ 5 + 4 * X ^ 4 + 3 * X ^ 3 +
        2 * X ^ 2 + 2 * X + 1))) := by sorry

end OMA.S_oeis_a253688_c2
