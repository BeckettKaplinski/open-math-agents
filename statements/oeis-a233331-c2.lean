-- corrects: oeis-a233331
import Mathlib

/-!
# OEIS A233331 的对称约化与列生成函数

采用 L. E. Jeffery 在 A233332/a233332_5.pdf 第 2 节图 3 的边角编码。
以 π/n 为角度单位，在菱形的两个 (n-k) 角各记录相邻两块砖在该顶点的
角度减一。按周向依次为 ((a,b),(c,d))，即
((n-1-j₄,j₁-1),(n-1-j₂,j₃-1))，每个坐标从 0 到 n-2。
四个顶点剩余角度非负，恰好给出下列四个和的不等式。
-/

namespace OMA.S_oeis_a233331_c2

open Finset PowerSeries

abbrev Candidate := (ℕ × ℕ) × (ℕ × ℕ)

def cores (n k : ℕ) : Finset Candidate :=
  let side := range (n - 1) ×ˢ range (n - 1)
  (side ×ˢ side).filter fun p =>
    p.1.1 + p.1.2 ≤ n - 2 + k ∧ p.2.1 + p.2.2 ≤ n - 2 + k ∧
    k - 2 ≤ p.1.2 + p.2.1 ∧ k - 2 ≤ p.2.2 + p.1.1

/-- 半周旋转及一条对角线的反射。 -/
def halfTurn (p : Candidate) : Candidate := (p.2, p.1)

def mirror (p : Candidate) : Candidate := (p.1.swap, p.2.swap)

/-- 正方形的四分之一周旋转改变所记录的端点，故每个角都要取补角。 -/
def quarterTurn (n : ℕ) (p : Candidate) : Candidate :=
  ((n - 2 - p.1.2, n - 2 - p.2.1), (n - 2 - p.2.2, n - 2 - p.1.1))

def fourImages (p : Candidate) : Finset Candidate :=
  {p, halfTurn p, mirror p, halfTurn (mirror p)}

/-- 固定中心菱形的所有等距变换给出的轨道。 -/
def orbit (n k : ℕ) (p : Candidate) : Finset Candidate :=
  if n = 2*k then fourImages p ∪ fourImages (quarterTurn n p) else fourImages p

/-- 按轨道去重，列开始之前补零。 -/
def T (n k : ℕ) : ℕ :=
  if 1 ≤ k ∧ 2*k ≤ n then ((cores n k).image (orbit n k)).card else 0

noncomputable def column (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (T n k : ℚ)

noncomputable def denominator : PowerSeries ℚ := (1 + X)^2 * (1 - X)^5

/-- A233329 从第 0 项开始，以其原始生成函数定义。 -/
noncomputable def A233329 (i : ℕ) : ℚ :=
  coeff i ((1 + 4*X + X^2 : PowerSeries ℚ) * denominator⁻¹)

/-- 第一列的精确生成函数、偏移两位的系数恒等式，以及每列的公共分母。
分母常数项为 1，故在形式幂级数环中交叉相乘等价于原有理式。 -/
theorem main :
    column 1 * denominator = X^2 * (1 + 4*X + X^2) ∧
    (∀ i : ℕ, (T (i+2) 1 : ℚ) = A233329 i) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ G : Polynomial ℚ, column k * denominator = (G : PowerSeries ℚ) := by
  sorry

end OMA.S_oeis_a233331_c2
