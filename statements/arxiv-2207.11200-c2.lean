-- corrects: arxiv-2207.11200
import Mathlib

/-!
Evans 与 Hendel，An Infinite 2-Dimensional Array Associated With Electric Circuits
（https://arxiv.org/abs/2207.11200，§§3–6、式 (8.1)、猜想 13.1 和推论 13.2）。

原网格为单位电阻。每次约化都按图 5 把正三角形变为星形，再将共点的臂
在边界处串联，在内部变回三角形。用三个非负坐标 (i,k,h) 表示当前 m 行网格
中第 r 行、第 d 条对角线上的正三角形，其中 i=d-1，k=r-d，h=m-r。
因此 m=i+k+h+1。每次向上追溯一轮，三个坐标之和增加 1。

猜想 13.1 的印刷矩阵从 n'₂ 排到 n'_{2+2j}，有 j+1 行，右端却按 j 行
计数。下文以实际阶数为变量给出全阶公式，同时否定照印刷下标理解的等式。
最后一项无条件排除任意起点、任意正阶的复系数齐次线性递推。
-/

namespace OMA.S_arxiv_2207_11200_c2

structure Triangle where
  left : ℚ
  right : ℚ
  base : ℚ

/-- 三角形变换成星形后，通向顶点、左下角和右下角的三臂。 -/
def topArm (t : Triangle) : ℚ := t.left * t.right / (t.left + t.right + t.base)
def leftArm (t : Triangle) : ℚ := t.left * t.base / (t.left + t.right + t.base)
def rightArm (t : Triangle) : ℚ := t.right * t.base / (t.left + t.right + t.base)

/-- 与边界距离为零时只有两臂。否则第三臂 z 与所求边相对。 -/
def link (dist : ℕ) (x y z : ℚ) : ℚ :=
  if dist = 0 then x + y else x + y + x * y / z

abbrev Grid := ℕ → ℕ → ℕ → Triangle

/-- 新正三角形的三个顶点为原网格中上、左下、右下三个正三角形的中心。
三条边分别利用原网格中与这三个三角形相邻的左方、右方和下方三角形。 -/
def contract (g : Grid) (i k h : ℕ) : Triangle :=
  let t := g i k (h+1)
  let l := g i (k+1) h
  let r := g (i+1) k h
  ⟨link i (leftArm t) (topArm l) (rightArm (g (i-1) (k+1) (h+1))),
   link k (rightArm t) (topArm r) (leftArm (g (i+1) (k-1) (h+1))),
   link h (rightArm l) (leftArm r) (topArm (g (i+1) (k+1) (h-1)))⟩

def grid : ℕ → Grid
  | 0 => fun _ _ _ => ⟨1, 1, 1⟩
  | s+1 => contract (grid s)

/-- 式 (8.1) 的 T^s_{2s-1,1,L}。从 4s 行开始，约化 s 次后还剩 3s 行。 -/
def leftDiagonal (s : ℕ) : ℚ := (grid s 0 (2*s-2) (s+1)).left

/-- 从 s = 2 开始按指定分母 2^(4s-7) 取分子，保留未约分的因子。 -/
def numerator (s : ℕ) : ℚ := 2 ^ (4 * s - 7) * leftDiagonal s

def hankel (j : ℕ) : Matrix (Fin j) (Fin j) ℚ :=
  Matrix.of fun i k => numerator (2 + i.val + k.val)

def HasLHRCC : Prop :=
  ∃ m r : ℕ, 2 ≤ m ∧ 0 < r ∧ ∃ c : Fin r → ℂ, ∀ t ≥ m,
    (numerator (t + r) : ℂ) = ∑ k : Fin r, c k * (numerator (t + k.val) : ℂ)

theorem main :
    (∀ j : ℕ, (hankel j).det = 9 ^ ((j - 1) * j / 2)) ∧
    (¬ ∀ j : ℕ, 2 ≤ j → (hankel (j + 1)).det = 9 ^ ((j - 1) * j / 2)) ∧
    (∀ s : ℕ, 2 ≤ s → ∃ z : ℕ, numerator s = z) ∧
    ¬ HasLHRCC := by sorry

end OMA.S_arxiv_2207_11200_c2
