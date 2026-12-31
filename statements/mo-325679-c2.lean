-- corrects: mo-325679
import Mathlib

namespace OMA.S_mo_325679_c2

open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

/-!
MathOverflow 325679 问仅由有界性、零均值和协方差能否推出围绕 n 的集中界。
这里采用 Hanson–Wright 的两段指数，坐标界为 1，常数与维数、协方差和分布无关。
同时加入原题编辑中提出的全部边缘正则性。若此时仍不成立，去掉这些条件也不成立。
坐标之间不假设独立。
-/

/-- 相对于 Lebesgue 测度的连续偶密度，在非负半轴上单调不增。 -/
def RegularMarginal (ν : Measure ℝ) : Prop :=
  ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f (-x) = f x) ∧
    AntitoneOn f (Set.Ici 0) ∧ ν = volume.withDensity (fun x => ENNReal.ofReal (f x))

/-- 逆协方差矩阵对应的二次型。 -/
noncomputable def quad {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, S⁻¹ i j * (x i * x j)

/-- Hanson–Wright 指数中的两个尺度分别使用 Frobenius 范数平方和 Euclidean 算子范数。 -/
noncomputable def hwRate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : ℝ :=
  min (t ^ 2 / (∑ i, ∑ j, (A i j) ^ 2)) (t / ‖A‖)

theorem main :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 0 < n → ∀ (Ω : Type) [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (X : Fin n → Ω → ℝ) (S : Matrix (Fin n) (Fin n) ℝ),
        S.PosDef →
        (∀ i, AEMeasurable (X i) μ) →
        (∀ᵐ ω ∂μ, ∀ i, |X i ω| ≤ 1) →
        (∀ i, ∫ ω, X i ω ∂μ = 0) →
        (∀ i j, covariance (X i) (X j) μ = S i j) →
        (∀ i, RegularMarginal (μ.map (X i))) →
        ∀ t : ℝ, 0 < t →
          μ.real {ω | t ≤ |quad S (fun i => X i ω) - n|} ≤
            C * Real.exp (-c * hwRate S⁻¹ t) := by
  sorry

end OMA.S_mo_325679_c2
