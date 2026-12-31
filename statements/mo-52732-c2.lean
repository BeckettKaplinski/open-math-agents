-- corrects: mo-52732
import Mathlib

/-!
原题 https://mathoverflow.net/questions/52732
用半开矩形分割，标签取在闭包上。任意正标距允许缩放，因而可用最大范数闭球。
只在闭单位正方形内要求非负。对任意候选积分值的等价式同时给出两个方向和积分值相等。
-/

namespace OMA.S_mo_52732_c2

def unitSquare : BoxIntegral.Box (Fin 2) := ⟨fun _ => 0, fun _ => 1, fun _ => zero_lt_one⟩

theorem main : ∀ f : (Fin 2 → ℝ) → ℝ,
    (∀ x ∈ Set.Icc (0 : Fin 2 → ℝ) 1, 0 ≤ f x) → ∀ y : ℝ,
    BoxIntegral.HasIntegral unitSquare BoxIntegral.IntegrationParams.Henstock f
      BoxIntegral.BoxAdditiveMap.volume y ↔
    MeasureTheory.IntegrableOn f (Set.Icc (0 : Fin 2 → ℝ) 1) MeasureTheory.volume ∧
      y = ∫ x in Set.Icc (0 : Fin 2 → ℝ) 1, f x := by sorry

end OMA.S_mo_52732_c2
