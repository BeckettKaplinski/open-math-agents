-- corrects: mo-336907
import Mathlib

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix ENNReal

namespace OMA.S_mo_336907_c2

/-!
原题 https://mathoverflow.net/questions/336907
所引 Lemma 2 的原始常数见 https://i.sstatic.net/trpxu.jpg 。

用单位球面上的 Rayleigh 商下确界表示实对称矩阵的最小特征值。
样本矩阵以有限类型 I 标记行，行数 n 为 I 的基数，行的联合分布取乘积测度。
-/

abbrev Row (m : ℕ) := EuclideanSpace ℝ (Fin m)

noncomputable def leastEigenvalue {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  sInf (Set.range fun u : {v : Row m // ‖v‖ = 1} ↦
    u.val.ofLp ⬝ᵥ (A *ᵥ u.val.ofLp))

noncomputable def sampleCov {I : Type} [Fintype I] {m : ℕ} (x : I → Row m) :
    Matrix (Fin m) (Fin m) ℝ :=
  let X : Matrix I (Fin m) ℝ := Matrix.of fun i j ↦ x i j
  (Fintype.card I : ℝ)⁻¹ • (Xᵀ * X)

/-- 原引理的高斯最小特征值下界不成立，因而与最大特征值上界同时成立的断言也不成立。
对次高斯推广，若只控制单位方向的绝对次高斯参数，未控制白化后的参数，
则即使协方差为正数 s 乘单位阵，任意正比例下界的失败概率也可任意接近 1。
第二部分通过所有单位方向的均值和二阶矩指定中心和协方差。 -/
theorem main :
    (¬ ∀ (I : Type) [Fintype I] (m : ℕ) [NeZero m] (S : Matrix (Fin m) (Fin m) ℝ),
      2 * m ≤ Fintype.card I → S.PosSemidef →
      (Measure.pi fun _ : I ↦ multivariateGaussian 0 S)
        {x | leastEigenvalue (sampleCov x) < leastEigenvalue S / 9} ≤
          ENNReal.ofReal (4 * Real.exp (-(Fintype.card I : ℝ) / 2))) ∧
    (∀ (I : Type) [Fintype I] (m : ℕ) [NeZero m], 2 * m ≤ Fintype.card I →
      ∀ c p : ℝ, 0 < c → 0 < p → p < 1 →
      ∃ (μ : Measure (Row m)) (s : ℝ), IsProbabilityMeasure μ ∧ 0 < s ∧
        (∀ u : Row m, ‖u‖ = 1 →
          HasSubgaussianMGF (fun x ↦ ⟪u, x⟫) 1 μ ∧
          (∫ x, ⟪u, x⟫ ∂μ) = 0 ∧ (∫ x, ⟪u, x⟫ ^ 2 ∂μ) = s) ∧
        ENNReal.ofReal p < (Measure.pi fun _ : I ↦ μ)
          {x | leastEigenvalue (sampleCov x) <
            c * leastEigenvalue (s • (1 : Matrix (Fin m) (Fin m) ℝ))}) := by
  sorry

end OMA.S_mo_336907_c2
