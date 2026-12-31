-- corrects: oeis-a253895
import Mathlib

/-!
# OEIS A253895 — Kival Ngaokrajang 的八边形扩张与 Colin Barker 的两个猜想

原条目 https://oeis.org/A253895
初始各轮 https://oeis.org/A253895/a253895_2.pdf
中缝细节 https://oeis.org/A253895/a253895_3.pdf

两种画法都以相接的两个正八边形的中心距为单位。边接触时用边的外法线，
顶点接触时用中心到顶点的射线。把第一对方向放在北偏西、北偏东各 45°，
两种画法就有同一组中心和接触方向。方向从北起顺时针编号为 0 到 7，
每个编号表示一个接触位置。两种画法各自的总数均为 a n。

条目以图说明生长，以下明确采用图中的同步扩张约定。沿入射方向向前，
向左、右各转 45°，这两个接触位置之间隔一个位置。多条分支到达同一中心时，
只放一个八边形，取所有入射方向都允许的出口，避免切入另一个父八边形。
左右两翼在对称轴上会合。只保存右半边，轴上须同时考虑镜像入射。
两翼不能穿过对方，回到种子的位置也不再放置。不同中心的同轮新八边形
分别计数，即使它们部分相交，见第二幅图第 10、11 轮的中缝。

这些局部规则的几何含义如下。每步都在斜向与正向之间切换，故同一轮
所有入射编号同奇偶。一个出口若只对部分入射合法，就与另一入射方向
成 135°，距该父中心仅 √(2-√2)，两种画法下均会相交。轴上汇合时也要
作此检查。轴外越界的分支会切入镜像八边形，轴上向左的分支由对称性恢复。
种子单独保留，因为第 8 轮从下方闭合时有一条分支会沿轴回到原点。
所有轮次都使用同一个扩张函数，序列下标 1 对应种子，0 只补生成函数常数项。
-/

namespace OMA.S_oeis_a253895_c2

/-- 中心坐标为 (x + u/√2, y + v/√2)。四个整数唯一确定这个点。 -/
structure Pt where
  x : ℤ
  u : ℤ
  y : ℤ
  v : ℤ
  deriving DecidableEq

def origin : Pt := ⟨0, 0, 0, 0⟩

def axis (p : Pt) : Prop := p.x = 0 ∧ p.u = 0

instance (p : Pt) : Decidable (axis p) := by unfold axis; infer_instance

/-- 精确判定 x + u/√2 ≥ 0。 -/
def rightHalf (p : Pt) : Bool :=
  if p.x < 0 then decide (0 ≤ p.u ∧ 2 * p.x ^ 2 ≤ p.u ^ 2)
  else if p.u < 0 then decide (p.u ^ 2 ≤ 2 * p.x ^ 2)
  else true

def move (p : Pt) (d : ℕ) : Pt :=
  match d % 8 with
  | 0 => { p with y := p.y + 1 }
  | 1 => { p with u := p.u + 1, v := p.v + 1 }
  | 2 => { p with x := p.x + 1 }
  | 3 => { p with u := p.u + 1, v := p.v - 1 }
  | 4 => { p with y := p.y - 1 }
  | 5 => { p with u := p.u - 1, v := p.v - 1 }
  | 6 => { p with x := p.x - 1 }
  | _ => { p with u := p.u - 1, v := p.v + 1 }

abbrev Hit := Pt × ℕ
abbrev Tile := Pt × List ℕ

def turns (d : ℕ) := [(d + 7) % 8, (d + 1) % 8]

/-- 一个中心的所有合法扩张，每条记录保留入射方向。 -/
def emit (t : Tile) : List Hit :=
  match t.2 with
  | [] => []
  | d :: ds =>
    let other := if axis t.1 then ds ++ (d :: ds).map (fun i => (8 - i) % 8) else ds
    ((turns d).filter fun k =>
      (other.all fun i => (turns i).contains k) &&
      rightHalf (move t.1 k) && decide (move t.1 k ≠ origin)).map fun k => (move t.1 k, k)

/-- 汇合所有到达同一中心的接触。 -/
def gather (l : List Hit) : List Tile :=
  (l.map Prod.fst).dedup.map fun p =>
    (p, (l.filter fun h => decide (h.1 = p)).map Prod.snd)

def step (l : List Tile) := gather (l.flatMap emit)

/-- 第 n+1 轮刚放置的八边形。种子的向前方向为北。 -/
def front : ℕ → List Tile
  | 0 => [(origin, [0])]
  | n + 1 => step (front n)

def weight (t : Tile) : ℕ := if axis t.1 then 1 else 2

def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => a n + ((front n).map weight).sum

open PowerSeries

/-- n > 8 的闭式及形式幂级数恒等式，后者乘去常数项为 -1 的分母。 -/
theorem main :
    (∀ n : ℕ, 8 < n → (a n : ℂ) = (-4 - Complex.I * (-Complex.I) ^ n + Complex.I * Complex.I ^ n -
      18 * (n : ℂ) + 8 * (n : ℂ) ^ 2) / 4) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X ^ 2 + 1)) =
      -X * (X ^ 12 - 2 * X ^ 10 - X ^ 8 + 2 * X ^ 6 + 2 * X ^ 5 + 2 * X ^ 4 + X ^ 3 + 2 * X ^ 2 + 1) := by
  sorry

end OMA.S_oeis_a253895_c2
