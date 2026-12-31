-- corrects: mo-296087
import Mathlib

/-!
# 正方形随机重心的分布

原题 https://mathoverflow.net/questions/296087 中的单位正方形。
按 (1,1)、(1,0)、(0,1)、(0,0) 的顺序，权重为 t、a、b、1-t-a-b。
前三个自由坐标给出标准单纯形的仿射参数化，故归一化体积就是均匀分布。
密度公式采用原帖中 Mateusz Kwaśnicki 提出的切片思路。
-/

namespace OMA.S_mo_296087_c2

open MeasureTheory
open scoped ENNReal

def simplex : Set (ℝ × ℝ × ℝ) :=
  {w | 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ∧ w.1 + w.2.1 + w.2.2 ≤ 1}

noncomputable def uniform : Measure (ℝ × ℝ × ℝ) :=
  (volume simplex)⁻¹ • volume.restrict simplex

noncomputable def phi (w : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (w.1 + w.2.1, w.1 + w.2.2)

noncomputable def density (p : ℝ × ℝ) : ℝ≥0∞ :=
  (volume simplex)⁻¹ * ENNReal.ofReal (min p.1 p.2 - max 0 (p.1 + p.2 - 1))

theorem main :
    IsProbabilityMeasure uniform ∧
    uniform.map phi = volume.withDensity density ∧
    (∀ p : ℝ × ℝ, 0 < density p ↔ 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧ p.2 < 1) ∧
    ∀ p : ℝ × ℝ, p ≠ (1/2, 1/2) → density p < density (1/2, 1/2) := by sorry

end OMA.S_mo_296087_c2
