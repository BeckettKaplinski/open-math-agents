-- corrects: mo-344658
import Mathlib

namespace OMA.S_mo_344658_c2

/-!
把闭凸集 C 外的函数值视为正无穷。对偶向量 y 的作用 y x 对应坐标中的内积。
取 f = ε g 即得到带指标函数的正则化问题。
-/

noncomputable def conjugate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (f : E → ℝ) (y : E →L[ℝ] ℝ) : ℝ :=
  sSup ((fun x => y x - f x) '' C)

def regular {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : F → ℝ) : Prop :=
  ContDiff ℝ 2 h ∧ LocallyLipschitz (fderiv ℝ (fderiv ℝ h))

/-- 内部四次连续可微、一阶导数满射且 Hessian 可逆是充分条件。
同时断言每个上确界都能达到。 -/
theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Set E) (f : E → ℝ), IsClosed C → ConvexOn ℝ C f → LowerSemicontinuousOn f C →
    (∀ x ∈ interior C, ContDiffAt ℝ 4 f x) →
    (∀ y : E →L[ℝ] ℝ, ∃ x ∈ interior C, fderiv ℝ f x = y) →
    (∀ x ∈ interior C, ∃ H : E ≃L[ℝ] (E →L[ℝ] ℝ),
      HasFDerivAt (fderiv ℝ f) (H : E →L[ℝ] (E →L[ℝ] ℝ)) x) →
    (∀ y : E →L[ℝ] ℝ, IsGreatest ((fun x => y x - f x) '' C) (conjugate C f y)) ∧
    regular (conjugate C f) := by sorry

end OMA.S_mo_344658_c2
