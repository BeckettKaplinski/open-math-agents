-- corrects: mo-92250
import Mathlib

/-!
在复射影直线的乘积上取 L = 𝒪(1,1)，d = 1。每个射影点用首个非零坐标
为 1 的齐次代表表示。完整线性系由所有双齐次 (1,1) 型式的张成直线组成。
奇点处两个方向的偏微分均为零。以行列式为 1 的补向量选取仿射坐标，
要求局部方程恰为非零常数乘 s t，即普通二重点。
-/
namespace OMA.S_mo_92250_c2

abbrev V := ℂ × ℂ
abbrev P1 := {x : V // x.1 = 1 ∨ (x.1 = 0 ∧ x.2 = 1)}
abbrev Surface := P1 × P1
abbrev Sections := V →ₗ[ℂ] V →ₗ[ℂ] ℂ

def det (x y : V) := x.1 * y.2 - x.2 * y.1

def Through (F : Sections) (p : Surface) : Prop := F p.1.val p.2.val = 0

def Singular (F : Sections) (p : Surface) : Prop :=
  (∀ y, F p.1.val y = 0) ∧ (∀ x, F x p.2.val = 0)

def Node (F : Sections) (p : Surface) : Prop :=
  Singular F p ∧ ∃ u v : V, det p.1.val u = 1 ∧ det p.2.val v = 1 ∧
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s t : ℂ,
      F (p.1.val + s • u) (p.2.val + t • v) = c * s * t

def nodalCurves (p q : Surface) : Set (Submodule ℂ Sections) :=
  {D | ∃ F : Sections, F ≠ 0 ∧ D = Submodule.span ℂ {F} ∧ Through F p ∧ Through F q ∧
    ∃ r : Surface, Node F r ∧ ∀ z, Singular F z → z = r}

theorem main : Module.finrank ℂ Sections = 4 ∧
    ∀ p q : Surface, p.1 ≠ q.1 → p.2 ≠ q.2 → (nodalCurves p q).ncard = 2 := by sorry

end OMA.S_mo_92250_c2
