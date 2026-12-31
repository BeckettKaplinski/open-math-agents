-- corrects: mo-79854
import Mathlib

/-!
Random distance matrices, https://mathoverflow.net/questions/79854

去掉原点的实线取诱导距离，是一维开子流形。
整张距离矩阵同分布蕴含经验谱同分布。
第二问计算 Mₙ/n 的特征值幂和的期望极限，不再额外除以样本数。
闭合路径积分公式也适用于固定维数的球面和环面上的均匀采样。
-/

namespace OMA.S_mo_79854_c2
open MeasureTheory Filter
open scoped Topology

abbrev Punctured := {x : ℝ // x ≠ 0}

variable {X : Type} [MetricSpace X]

noncomputable def distances {n : ℕ} (x : Fin n → X) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => dist (x i) (x j)

noncomputable def path : (p : ℕ) → X → (Fin p → X) → X → ℝ
  | 0, a, _, b => dist a b
  | p+1, a, x, b => dist a (x 0) * path p (x 0) (Fin.tail x) b

noncomputable def cycle (p : ℕ) (x : Fin (p+1) → X) : ℝ :=
  path p (x 0) (Fin.tail x) (x 0)

noncomputable abbrev iid {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (n : ℕ) :=
  Measure.pi fun _ : Fin n => μ

theorem main :
    (¬ Nonempty (ℝ ≃ₜ Punctured)) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
        [Measure.IsOpenPosMeasure μ],
      ∃ ν : Measure Punctured, IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧
        Measure.IsOpenPosMeasure ν ∧ ∀ n : ℕ,
          (iid μ n).map (fun x i j => distances x i j) =
            (iid ν n).map (fun x i j => distances x i j)) ∧
    (∀ {Y : Type} [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
        [BorelSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
        (D : ℝ) (_hD : 0 ≤ D) (_diam : ∀ a b : Y, dist a b ≤ D) (p : ℕ),
      Tendsto (fun n : ℕ => ∫ x, (((n : ℝ)⁻¹ • distances x) ^ (p+1)).trace ∂iid μ n)
        atTop (𝓝 (∫ x, cycle p x ∂iid μ (p+1)))) := by sorry

end OMA.S_mo_79854_c2
