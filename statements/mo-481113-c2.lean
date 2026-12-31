-- corrects: mo-481113
import Mathlib

/-!
# Karhunen–Loève 系数的绝对连续性
原题 https://mathoverflow.net/questions/481113

给出一个只涉及过程分布的充分条件。取两条独立同分布的样本路径，
将其按 cos θ、sin θ 线性组合。要求当 θ 趋于零时，每个 Borel 路径事件
的概率都收敛到原概率。这里要求逐集收敛，单有弱收敛不够。
这个条件不涉及特征函数、系数或密度，也不要求过程为高斯过程。

例如，可用有界连续偶函数 w 对中心高斯路径律 γ 加权，取 w 非负且积分为 1。
这通常产生非高斯过程。检验上述条件时，对 γ ⊗ γ 作正交旋转换元，
该乘积律保持不变，而权重变成 w(cos θ x - sin θ y) w(sin θ x + cos θ y)，
逐点趋于 w(x) w(y)。对任意固定路径事件用控制收敛即可。

对任意有限时间测度和任意归一化的连续协方差特征函数，先求出系数的
均值、二阶矩。在上述条件下，系数的分布绝对连续当且仅当特征值为正。
-/

namespace OMA.S_mo_481113_c2

open MeasureTheory Filter
open scoped Topology

theorem main :
    ∀ {T Ω : Type} [MetricSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
      [MeasurableSpace C(T, ℝ)] [BorelSpace C(T, ℝ)] [MeasurableSpace Ω]
      (μ : Measure T) [IsFiniteMeasure μ] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → C(T, ℝ)), Measurable X →
    (∀ t, MemLp (fun ω => X ω t) 2 P) →
    Integrable (fun t => ∫ ω, (X ω t)^2 ∂P) μ →
    (∀ t, (∫ ω, X ω t ∂P) = 0) →
    ∀ (φ : T → ℝ) (l : ℝ), Continuous φ →
    (∫ t, (φ t)^2 ∂μ) = 1 →
    (∀ᵐ t ∂μ, (∫ s, ProbabilityTheory.covariance (fun ω => X ω s) (fun ω => X ω t) P * φ s ∂μ)
      = l * φ t) →
    let ξ := fun ω => ∫ t, X ω t * φ t ∂μ
    (∫ ω, ξ ω ∂P) = 0 ∧ (∫ ω, (ξ ω)^2 ∂P) = l ∧
    ((∀ A : Set C(T, ℝ), MeasurableSet A →
      Tendsto (fun θ : ℝ => (P.prod P) {p | Real.cos θ • X p.1 + Real.sin θ • X p.2 ∈ A})
        (𝓝 0) (𝓝 (P {ω | X ω ∈ A}))) →
      (P.map ξ ≪ volume ↔ 0 < l)) := by sorry

end OMA.S_mo_481113_c2
