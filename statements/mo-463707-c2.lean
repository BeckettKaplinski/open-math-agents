-- corrects: mo-463707
import Mathlib

/-!
# 近等距映射下短测地段的端点
MathOverflow 463707，采用 Anton Petrunin 的提升论证。

假定 M 完备且 ε < 1。用目标空间中的径向测地线族给出充分条件。
若 r 小于 N 的单射半径，可在正规球内取 H(t,y) = expₚ(t logₚ y)。
这里只需要以像曲线起点为中心的球满足该条件。

端点比较适用于任意光滑曲线，包括仅局部最短的测地线。后者在 M 中
可能已经闭合。对最短测地段，长度等于端点距离，此时得到只含 N 中
弧长和弦长的不等式，排除了正长度测地段的像闭合的可能性。
-/

namespace OMA.S_mo_463707_c2

open Bundle Manifold Set
open scoped ContDiff ENNReal

/-- 从 p 到半径 r 的开球中各点连续选取等速最短径向线段。
按 Mathlib 的约定，曲线定义在实轴上，只对 [0,1] 施加条件。 -/
def HasRadials (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type} [EMetricSpace N] [ChartedSpace E N]
    [RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, E) y)]
    (p : N) (r : ℝ) : Prop :=
  ∃ H : ℝ → N → N,
    ContinuousOn (fun z : unitInterval × N => H z.1 z.2)
      (univ ×ˢ {y | edist p y < ENNReal.ofReal r}) ∧
    ∀ y, edist p y < ENNReal.ofReal r →
      H 0 y = p ∧ H 1 y = y ∧
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t => H t y) (Icc 0 1) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        pathELength 𝓘(ℝ, E) (fun u => H u y) s t = edist p y * edist s t

theorem main : ∀
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M N : Type) [EMetricSpace M] [EMetricSpace N] [CompleteSpace M]
    [ChartedSpace E M] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [RiemannianBundle (fun y : N => TangentSpace 𝓘(ℝ, E) y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : N => TangentSpace 𝓘(ℝ, E) y)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] [IsRiemannianManifold 𝓘(ℝ, E) N]
    (ε r : ℝ), 0 < ε → ε < min 1 (r / 100) →
    ∀ f : M → N, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f →
    (∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (1 - ε) * ‖v‖ ≤ ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v‖ ∧
      ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x v‖ ≤ (1 + ε) * ‖v‖) →
    ∀ a b : ℝ, a < b → ∀ γ : ℝ → M,
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ (Icc a b) →
    HasRadials E (f (γ a)) r →
    pathELength 𝓘(ℝ, E) (f ∘ γ) a b < ENNReal.ofReal r →
    ENNReal.ofReal (1 - ε) * edist (γ a) (γ b) ≤ edist (f (γ a)) (f (γ b)) ∧
    (f (γ a) = f (γ b) ↔ γ a = γ b) ∧
    (pathELength 𝓘(ℝ, E) γ a b = edist (γ a) (γ b) →
      ENNReal.ofReal (1 - ε) * pathELength 𝓘(ℝ, E) (f ∘ γ) a b ≤
        ENNReal.ofReal (1 + ε) * edist (f (γ a)) (f (γ b)) ∧
      (0 < pathELength 𝓘(ℝ, E) γ a b →
        0 < pathELength 𝓘(ℝ, E) (f ∘ γ) a b ∧ f (γ a) ≠ f (γ b))) := by sorry

end OMA.S_mo_463707_c2
