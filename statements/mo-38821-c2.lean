-- corrects: mo-38821
import Mathlib

namespace OMA.S_mo_38821_c2

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal

/-!
每条路径只抽取一次额外速率 Y。给定 Y 后，将独立的单位指数等待时间
分别除以 r + Y，得到相邻事件的时间间隔。形状 k 决定观察的到达序号
n = ⌈k⌉ 和 Y 的分布。特别地，0 < k < 1 时观察首次跳跃。
-/

/-- 额外速率的密度，定义在正半轴上。 -/
noncomputable def rateDensity (k r : ℝ) (n : ℕ) (y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ k * Gamma (n : ℝ) / (Gamma k * Gamma ((n : ℝ) - k)) *
    y ^ ((n : ℝ) - k - 1) / (r + y) ^ (n : ℝ))

noncomputable def excessLaw (k r : ℝ) (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (rateDensity k r n)

/-- 独立单位指数时钟的联合分布。 -/
noncomputable def clocks : Measure (ℕ → ℝ) :=
  letI := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  Measure.infinitePi (fun _ : ℕ => expMeasure 1)

noncomputable def gap (q : ℝ) (i : ℕ) (w : ℕ → ℝ) : ℝ := w i / q

/-- 第 j 次到达时刻，约定第零次为时间原点。 -/
noncomputable def arrival (r : ℝ) (j : ℕ) (ω : ℝ × (ℕ → ℝ)) : ℝ :=
  ∑ i ∈ Finset.range j, gap (r + ω.1) i ω.2

/-- 混合 Poisson 过程在时刻 t 已发生的事件数。 -/
noncomputable def countAt (r t : ℝ) (ω : ℝ × (ℕ → ℝ)) : ℕ :=
  ⨆ j : ℕ, if arrival r j ω ≤ t then j else 0

/-- 计数过程几乎处处无爆炸。它首次达到 n 的等待时间服从 Gamma(k,r)。 -/
theorem main : ∀ (k r : ℝ), 0 < k → 0 < r → (∀ j : ℕ, k ≠ (j : ℝ)) →
    let n := ⌈k⌉₊
    let μ := excessLaw k r n
    let P := μ.prod clocks
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure P ∧
    (∀ᵐ y ∂μ, 0 < y ∧ iIndepFun (gap (r + y)) clocks ∧
      ∀ i, HasLaw (gap (r + y) i) (expMeasure (r + y)) clocks) ∧
    (∀ t, Measurable (countAt r t)) ∧
    (∀ᵐ ω ∂P, StrictMono (fun j => arrival r j ω) ∧
      Tendsto (fun j => arrival r j ω) atTop atTop ∧
      countAt r 0 ω = 0 ∧ Monotone (fun t => countAt r t ω) ∧
      (∀ j : ℕ, 0 < j → ∀ t : ℝ, j ≤ countAt r t ω ↔ arrival r j ω ≤ t) ∧
      IsLeast {t : ℝ | 0 ≤ t ∧ n ≤ countAt r t ω} (arrival r n ω)) ∧
    HasLaw (fun ω => sInf {t : ℝ | 0 ≤ t ∧ n ≤ countAt r t ω})
      (gammaMeasure k r) P := by
  sorry

end OMA.S_mo_38821_c2
