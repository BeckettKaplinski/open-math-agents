-- corrects: mo-406510
import Mathlib

/-!
MathOverflow 406510 询问 U(n) 上迹的模对归一化 Haar 测度的积分。
对每个正整数 n，下述公式给出这个积分的值和截断误差界。
有限和的系数由显式整数矩阵的公共零空间维数决定，可用高斯消元求得。
https://mathoverflow.net/questions/406510
-/

namespace OMA.S_mo_406510_c2

open MeasureTheory Filter
open scoped Topology
noncomputable section

abbrev G (n : ℕ) := Matrix.unitaryGroup (Fin n) ℂ
abbrev Word (n j : ℕ) := Fin j → Fin n × Fin n
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- 标准表示与其对偶的张量积取 j 次张量幂后，矩阵 A 的无穷小作用。
每一项在第 r 个位置分别对标准因子和对偶因子作用 A 和 -Aᵀ，
在其余位置作用恒等矩阵。 -/
def generator {n : ℕ} (j : ℕ) (A : Mat n) : Matrix (Word n j) (Word n j) ℂ :=
  Matrix.of fun a b => ∑ r : Fin j,
    (∏ s ∈ Finset.univ.erase r,
      (1 : Mat n) (a s).1 (b s).1 * (1 : Mat n) (a s).2 (b s).2) *
    (A (a r).1 (b r).1 * (1 : Mat n) (a r).2 (b r).2 -
      (1 : Mat n) (a r).1 (b r).1 * A (b r).2 (a r).2)

/-- 将 A 取为各矩阵单位，得到 n² 个 n^(2j) 阶整数矩阵。这里取其公共零空间的维数。 -/
def multiplicity (n j : ℕ) : ℕ :=
  Module.finrank ℂ (⨅ i : Fin n, ⨅ k : Fin n,
    LinearMap.ker (generator j (Matrix.single i k (1 : ℂ))).toLin' :
    Submodule ℂ (Word n j → ℂ))

/-- 在多项式中将每个单项式 X^j 替换为相应的归一化重数。 -/
def evaluate (n : ℕ) (p : Polynomial ℝ) : ℝ :=
  ∑ j ∈ p.support, p.coeff j * ((multiplicity n j : ℝ) / ((n : ℝ) ^ 2) ^ j)

/-- 用 m 次 Bernstein 多项式逼近平方根，得到维数 n 下的有限和。 -/
def approximation (n m : ℕ) : ℝ :=
  n * ∑ k : Fin (m + 1), Real.sqrt ((k : ℝ) / m) *
    evaluate n (bernsteinPolynomial ℝ m k)

/-- 对所有正整数 n，迹的 Haar L¹ 范数等于上述有限和的极限。
对每个正整数 m，截断误差不超过 n / √m。 -/
theorem main : ∀ (n : ℕ), 0 < n →
    ∀ [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n))
      [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
    let I := ∫ U : G n, ‖Matrix.trace U.val‖ ∂μ
    Tendsto (approximation n) atTop (𝓝 I) ∧
      ∀ m : ℕ, 0 < m → |approximation n m - I| ≤ n / Real.sqrt m := by
  sorry

end
end OMA.S_mo_406510_c2
