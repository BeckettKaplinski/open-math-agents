-- corrects: mo-270722
import Mathlib

/-!
MathOverflow 270722, Constructive Central Limit Theorem.
按作者在评论 669596 中的澄清，允许为每个样本量选择任意联合分布。
这里考察原题给出的定量要求，指数和常数均可依赖单个样本的分布。
-/
namespace OMA.S_mo_270722_c2

open MeasureTheory ProbabilityTheory

/-- 在独立同分布的乘积测度下取标准化和的分布。 -/
noncomputable def sumLaw (ν : Measure ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => ν)).map
    (fun x : Fin n → ℝ => (∑ i, x i) / Real.sqrt n)

theorem main : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
    Integrable id ν → (∫ x : ℝ, x ∂ν) = 0 →
    Integrable (fun x : ℝ => x ^ 2) ν → (∫ x : ℝ, x ^ 2 ∂ν) = 1 →
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, 0 < n →
      ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
        π.map Prod.fst = sumLaw ν n ∧ π.map Prod.snd = gaussianReal 0 1 ∧
        Integrable (fun z : ℝ × ℝ => (z.2 - z.1) ^ 2) π ∧
        (N ≤ n → (∫ z, (z.2 - z.1) ^ 2 ∂π) ≤ C * (n : ℝ) ^ (-α)) := by sorry

end OMA.S_mo_270722_c2
