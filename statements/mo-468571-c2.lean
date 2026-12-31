-- corrects: mo-468571
import Mathlib

/-!
MathOverflow 468571 的分数阶情形。取区间 (0,π) 上的谱 Dirichlet
半 Laplacian √(-Δ_D)。正弦模态 sin(n x) 的 Dirichlet 特征值为 n²，
故其半阶热流的乘子为 exp(-t n)。从 n = 0 求和时零项恒为零。

对任意 L² 初值，用均匀随机变量 Y 和显式非负权重表示热流。
这是终点加权的期望公式，权重是圆周 Poisson 核与其反射项之差的一半。
-/
namespace OMA.S_mo_468571_c2

open Real MeasureTheory ProbabilityTheory
noncomputable section

def intervalLaw : Measure ℝ := cond volume (Set.Ioo 0 π)

def poissonPart (r z : ℝ) : ℝ :=
  (1 - r * cos z) / (1 - 2 * r * cos z + r^2)

def weight (t x y : ℝ) : ℝ :=
  poissonPart (exp (-t)) (x - y) - poissonPart (exp (-t)) (x + y)

def halfHeatTerm (f : ℝ → ℝ) (t x : ℝ) (n : ℕ) : ℝ :=
  exp (-t * n) * sin (n * x) *
    ((2 / π) * ∫ y in Set.Ioo 0 π, sin (n * y) * f y)

theorem main :
    IsProbabilityMeasure intervalLaw ∧
    ∀ t x : ℝ, 0 < t → x ∈ Set.Ioo 0 π →
    (∀ y ∈ Set.Ioo 0 π, 0 ≤ weight t x y) ∧
    ∀ (f : ℝ → ℝ), MemLp f 2 (volume.restrict (Set.Ioo 0 π)) →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y : Ω → ℝ), MeasurePreserving Y P intervalLaw →
      Integrable (fun ω => weight t x (Y ω) * f (Y ω)) P ∧
      HasSum (halfHeatTerm f t x) (∫ ω, weight t x (Y ω) * f (Y ω) ∂P) := by sorry

end
end OMA.S_mo_468571_c2
