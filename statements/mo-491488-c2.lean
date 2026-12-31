-- corrects: mo-491488
import Mathlib

namespace OMA.S_mo_491488_c2

open MeasureTheory ProbabilityTheory Filter
open scoped unitInterval Topology

/-!
针对原帖及评论中的 Taylor 截断问题，给出一阶近似的显式双边误差界。
对固定正成功概率，误差为 O(n⁻²)，并给出验证首项系数的极限。
-/
noncomputable def m (n : ℕ) (p : I) (t : ℝ) : ℝ :=
  ∫ k, Real.exp (t / ((k : ℝ) + 1)) ∂(binomial n p)

theorem main :
    ∀ (p : I) (t : ℝ),
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ) (n : ℕ),
      HasLaw X (binomial n p) P →
      let M := ∫ ω, Real.exp (t / ((X ω : ℝ) + 1)) ∂P
      M = m n p t ∧
      if (p : ℝ) = 0 then M = Real.exp t else
        let a := (1 - (1 - (p : ℝ)) ^ (n + 1)) / (((n : ℝ) + 1) * p)
        0 ≤ M - 1 - t * a ∧
        M - 1 - t * a ≤ 2 * t^2 * Real.exp |t| /
          (((n : ℝ) + 1) * (n + 2) * (p : ℝ)^2)) ∧
    (0 < (p : ℝ) → Tendsto (fun n : ℕ => ((n : ℝ) + 1) * p * (m n p t - 1))
      atTop (𝓝 t)) := by sorry

end OMA.S_mo_491488_c2
