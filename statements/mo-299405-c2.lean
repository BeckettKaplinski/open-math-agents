-- corrects: mo-299405
import Mathlib

/-!
# i.i.d. 样本的经验对数似然集中界

原题 https://mathoverflow.net/questions/299405

采样分布 P 与相对于 μ 归一化的候选密度 f 可以无关。前两式给出
任意阈值的上下尾界，取阈值为均值加减偏差即可用于均值附近的集中。
矩采用非负扩展积分，允许无穷大。若 P 的密度恰为 f，正阶矩就是
对 μ 积分的 f^(1+s)，其有限性不能单由归一化推出。

后两式直接使用密度归一化。若 g 支配采样分布的密度，候选模型的
经验对数似然超过 g 的经验对数似然至少 t 的概率至多为 exp(-n*t)。
这涵盖 g 为真实密度的情形。常数上界 g = exp(b) 给出确定阈值 b+t。
-/

namespace OMA.S_mo_299405_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- 每个样本的平均对数似然。零密度给出负无穷，对应样本似然为零。 -/
noncomputable def logLikelihood {Ω α : Type} {n : ℕ}
    (X : Fin n → Ω → α) (f : α → ℝ≥0∞) (ω : Ω) : EReal :=
  (∑ i, ENNReal.log (f (X i ω))) / (n : EReal)

theorem main :
    ∀ {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α]
      (Q : Measure Ω) [IsProbabilityMeasure Q] (P : Measure α) [IsProbabilityMeasure P]
      (μ : Measure α) (f : α → ℝ≥0∞), Measurable f → (∫⁻ x, f x ∂μ) = 1 →
    ∀ (n : ℕ), 0 < n → ∀ (X : Fin n → Ω → α),
      (∀ i, Measurable (X i)) → iIndepFun X Q → (∀ i, HasLaw (X i) P Q) →
      (∀ a s : ℝ, 0 < s →
        Q {ω | (a : EReal) ≤ logLikelihood X f ω} ≤
          (∫⁻ x, (f x) ^ s ∂P) ^ n / ENNReal.ofReal (Real.exp (n * a * s))) ∧
      (∀ a s : ℝ, s < 0 →
        Q {ω | logLikelihood X f ω ≤ (a : EReal)} ≤
          (∫⁻ x, (f x) ^ s ∂P) ^ n / ENNReal.ofReal (Real.exp (n * a * s))) ∧
      (∀ g : α → ℝ≥0∞, Measurable g → (∀ᵐ x ∂P, g x ≠ ∞) → P ≤ μ.withDensity g →
        ∀ t : ℝ, 0 < t →
          Q {ω | logLikelihood X g ω + (t : EReal) ≤ logLikelihood X f ω} ≤
            ENNReal.ofReal (Real.exp (-(n * t)))) ∧
      (∀ b : ℝ, P ≤ ENNReal.ofReal (Real.exp b) • μ → ∀ t : ℝ, 0 < t →
        Q {ω | ((b + t : ℝ) : EReal) ≤ logLikelihood X f ω} ≤
          ENNReal.ofReal (Real.exp (-(n * t)))) := by sorry

end OMA.S_mo_299405_c2
