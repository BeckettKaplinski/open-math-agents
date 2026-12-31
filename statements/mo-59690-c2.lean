-- corrects: mo-59690
import Mathlib

/-!
# 聚焦反应扩散方程的全局 L² 存在性
原题 https://mathoverflow.net/questions/59690

取 N = 1，此时临界指数 4/N = 4，实值反应项 κ|u|⁴u = κu⁵。
考察非负初值的非负解。对每个 κ > 0 构造不能延续至时间 1 的初值，
从而否定对所有初值统一选择小正系数的全局存在结论。

采用 u_t - u_xx = κu⁵ 的弱形式。任意有限空间区间上的测试函数
在两端连同一阶导数消失，时间测试函数在终点消失。分部积分后
初值作为时间边界项出现。要求 L² 时间连续及反应项局部可积。
结论是有限时间内不存在贯穿整个闭时间段的解，不断言范数的极限。
-/

namespace OMA.S_mo_59690_c2

open MeasureTheory Set

def solves (κ T : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemLp (u t) 2 volume ∧ ∀ᵐ x, 0 ≤ u t x) ∧
  (u 0 =ᵐ[volume] f) ∧
  (∀ t ∈ Icc 0 T, Filter.Tendsto
    (fun s => eLpNorm (u s - u t) 2 volume)
    (nhdsWithin t (Icc 0 T)) (nhds 0)) ∧
  ∀ a b : ℝ, a < b →
    IntegrableOn (fun p : ℝ × ℝ => u p.1 p.2 ^ 5) (Icc 0 T ×ˢ Icc a b) ∧
    ∀ η η' φ φ' φ'' : ℝ → ℝ,
      (∀ t, HasDerivAt η (η' t) t) → Continuous η' → η T = 0 →
      (∀ x, HasDerivAt φ (φ' x) x) → (∀ x, HasDerivAt φ' (φ'' x) x) →
      Continuous φ'' → φ a = 0 → φ b = 0 → φ' a = 0 → φ' b = 0 →
      let g := fun t x => u t x * (η' t * φ x + η t * φ'' x) +
        κ * u t x ^ 5 * η t * φ x
      IntegrableOn (fun t => ∫ x in Icc a b, g t x) (Icc 0 T) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), IntegrableOn (g t) (Icc a b)) ∧
      (∫ t in Icc 0 T, ∫ x in Icc a b, g t x) +
        η 0 * (∫ x in Icc a b, f x * φ x) = 0

theorem main : ∀ κ : ℝ, 0 < κ → ∃ f : ℝ → ℝ,
    MemLp f 2 volume ∧ (∀ x, 0 ≤ f x) ∧ ¬ ∃ u, solves κ 1 f u := by sorry

end OMA.S_mo_59690_c2
