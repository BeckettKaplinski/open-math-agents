-- corrects: mo-460983
import Mathlib

/-!
# Dirichlet 逆算子与全空间微分表达式

原题 https://mathoverflow.net/questions/460983

按题中 L²(ℝᵈ) 的写法，先将输入限制到 O，解 Dirichlet 问题，将解零延拓，
再在全空间分布意义下作用 A。这样可以检验边界通量。若先在 O 内作用 A
再延拓结果，就会丢掉这一项。

E 是欧氏空间，V 和 W 是有限维实内积空间。B 作用在一阶导数矩阵上，
即 B(Du) = ∑ bᵢ ∂ᵢu。标量梯度对应 V = ℝ，W = E 的对偶，B 为恒等。
复系统可分解为实部和虚部，公共的相位因子在二次型中抵消。
-/

namespace OMA.S_mo_460983_c2

open MeasureTheory
open scoped ENNReal ContDiff

variable {E V W : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- 用局部正则定义函数描述 C¹˒¹ 边界。 -/
def IsC11Domain (O : Set E) : Prop :=
  IsOpen O ∧ IsConnected O ∧ Bornology.IsBounded O ∧
    ∀ x ∈ frontier O, ∃ (U : Set E) (ρ : E → ℝ),
      IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 1 ρ U ∧ LocallyLipschitzOn U (fderiv ℝ ρ) ∧
      ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧ ∀ y ∈ U, y ∈ O ↔ 0 < ρ y

/-- 常系数一阶算子的符号在每个非零实余向量处满列秩。 -/
def FullRank (B : (E →L[ℝ] V) →L[ℝ] W) : Prop :=
  ∀ ξ : E →L[ℝ] ℝ, ξ ≠ 0 → Function.Injective (fun v : V ↦ B (ξ.smulRight v))

variable [MeasureSpace E]

/-- 可测正定对称系数，系数及其逆本质有界。 -/
def Elliptic (O : Set E) (g : E → W →L[ℝ] W) : Prop :=
  MemLp g ∞ (volume.restrict O) ∧
  ∃ k : E → W →L[ℝ] W, MemLp k ∞ (volume.restrict O) ∧
    ∀ᵐ x ∂(volume.restrict O),
      (∀ v w, inner ℝ (g x v) w = inner ℝ v (g x w)) ∧
      (∀ w, w ≠ 0 → 0 < inner ℝ (g x w) w) ∧
      (∀ w, k x (g x w) = w) ∧ (∀ w, g x (k x w) = w)

/-- 在 Lipschitz 域上，零延拓属于 H¹ 等价于零迹。
这里要求 u 和 Du 的零延拓满足全空间弱导数恒等式。 -/
def ZeroTraceH1 (O : Set E) (u : E → V) (Du : E → E →L[ℝ] V) : Prop :=
  MemLp u 2 (volume.restrict O) ∧ MemLp Du 2 (volume.restrict O) ∧
  ∀ (v : E) (ψ : E → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ x in O, (fderiv ℝ ψ x v) • u x) = -(∫ x in O, ψ x • Du x v)

/-- 零延拓的弱梯度在域外为零，故全空间分布的配对可在 O 上积分。
不对测试函数的边界值加限制。 -/
noncomputable def action (O : Set E) (B : (E →L[ℝ] V) →L[ℝ] W)
    (g : E → W →L[ℝ] W) (Du : E → E →L[ℝ] V) (φ : E → V) : ℝ :=
  ∫ x in O, inner ℝ (g x (B (Du x))) (B (fderiv ℝ φ x))

/-- Dirichlet 逆的图。弱方程在 H¹₀ 的稠密子空间 C∞_c(O) 上检验。 -/
def DirichletSolution (O : Set E) (B : (E →L[ℝ] V) →L[ℝ] W)
    (g : E → W →L[ℝ] W) (f : Lp V 2 (volume : Measure E))
    (u : E → V) (Du : E → E →L[ℝ] V) : Prop :=
  ZeroTraceH1 O u Du ∧
  ∀ φ : E → V, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
    action O B g Du φ = ∫ x in O, inner ℝ (φ x) (f x)

/-- 是否存在有界的全空间 L² 算子表示 A 作用于零延拓的 Dirichlet 解？
结论要求对所有全空间测试函数都成立，包括跨越边界的测试函数。 -/
theorem main :
    ∀ (E V W : Type)
      [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
      [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
      [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W]
      (O : Set E) (B : (E →L[ℝ] V) →L[ℝ] W) (g : E → W →L[ℝ] W),
      IsC11Domain O → FullRank B → Elliptic O g →
      ∃ (T : Lp V 2 (volume : Measure E) →ₗ[ℝ] Lp V 2 (volume : Measure E)) (C : ℝ),
        0 ≤ C ∧ (∀ f, ‖T f‖ ≤ C * ‖f‖) ∧
        ∀ (f : Lp V 2 (volume : Measure E)) (u : E → V) (Du : E → E →L[ℝ] V),
          DirichletSolution O B g f u Du →
          ∀ φ : E → V, ContDiff ℝ ∞ φ → HasCompactSupport φ →
            action O B g Du φ = ∫ x, inner ℝ (φ x) (T f x) := by sorry

end OMA.S_mo_460983_c2
