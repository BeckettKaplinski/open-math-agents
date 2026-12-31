-- corrects: oeis-a392132
import Mathlib

/-!
# Pell 循环矩阵的 permanent 与 determinant 之比

https://oeis.org/A392132 与 https://oeis.org/A392131

首行先向右轮换一次，此后每行再右移一次。按零起点编号，
第 (i,j) 项为 P((j-i-1) mod n)，即 P(n-1-((i-j) mod n))。
例如 n = 4 的首行为 [5, 0, 1, 2]，对应的行列式为 +640。
-/

namespace OMA.S_oeis_a392132_c2

/-- Pell 数列 A000129。 -/
def pell : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * pell (n + 1) + pell n

/-- 以倒序 Pell 向量为第一列的循环矩阵。 -/
def circ (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.circulant fun k : Fin n => (pell (n - 1 - k.val) : ℤ)

/-- A392132。 -/
def a (n : ℕ) : ℤ := Matrix.permanent (circ n)

/-- A392131，保留行列式的符号。 -/
def d (n : ℕ) : ℤ := Matrix.det (circ n)

theorem main : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (d n : ℝ)) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a392132_c2
