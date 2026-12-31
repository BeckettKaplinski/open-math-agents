-- corrects: mo-447944
import Mathlib

/-!
# Detecting non-affine automorphisms of a translation surface
https://mathoverflow.net/questions/447944

沿用 Sam Nead 建议的一致化思路。输入包括以曲面上每一点为中心的全纯圆盘覆盖，
可由同一覆盖改选中心得到。判据比较旋转前后覆盖映射在圆盘上给出的等价关系。
证明从覆盖映射的性质推出自同构的提升和下降。

用归一化的局部全纯原函数表示微分。在非零点，它们的增量给出平坦坐标。
在零点，原函数给出分支坐标，仿射关系依然有意义。
-/

open Filter Metric
open scoped Topology Manifold

namespace OMA.S_mo_447944_c2

abbrev disc : Set ℂ := ball (0 : ℂ) 1

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- 非零全纯 1-form 的局部积分芽。每个原函数只在相应基点的邻域内使用。 -/
structure Differential (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  W : X → X → ℂ
  base : ∀ x, W x x = 0
  hol : ∀ x, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (W x) y
  overlap : ∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ t in 𝓝 y, W y t = W x t - W x y
  nonzero : ∃ x, mfderiv 𝓘(ℂ) 𝓘(ℂ) (W x) x ≠ 0

/-- 带中心的圆盘覆盖。局部逆分支给出覆盖映射在每一点附近的双全纯性。 -/
structure Uniformization (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] where
  p : X → ℂ → X
  center : ∀ x, p x 0 = x
  onto : ∀ x t, ∃ z ∈ disc, p x z = t
  cover : ∀ x, IsCoveringMap (fun z : disc => p x z)
  hol : ∀ x z, z ∈ disc → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (p x) z
  branch : ∀ x z, z ∈ disc → ∃ q : X → ℂ,
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) q (p x z) ∧
    (∀ᶠ w in 𝓝 z, q (p x w) = w) ∧ (∀ᶠ t in 𝓝 (p x z), p x (q t) = t)

def Bihol (f : X ≃ₜ X) : Prop :=
  MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f.symm

def FlatLaw (ω : Differential X) (f : X ≃ₜ X) (A : ℂ → ℂ) : Prop :=
  ∀ t, ∀ᶠ u in 𝓝 t, ω.W (f t) (f u) = A (ω.W t u)

/-- 微分的零点即局部原函数的分支点，在该点的任意邻域内原函数都不是单射。 -/
def ZeroAt (ω : Differential X) (t : X) : Prop :=
  ¬ ∃ U ∈ 𝓝 t, Set.InjOn (ω.W t) U

def AffinePlus (ω : Differential X) (f : X ≃ₜ X) : Prop :=
  (∀ t, ZeroAt ω (f t) ↔ ZeroAt ω t) ∧
  ∃ A : ℂ ≃ₗ[ℝ] ℂ, 0 < A.toLinearMap.det ∧ FlatLaw ω f A

/-- 只用覆盖映射的取值判断旋转是否保持纤维关系。 -/
def Matches (P : Uniformization X) (x y : X) (c : ℂ) : Prop :=
  ‖c‖ = 1 ∧ ∀ z ∈ disc, ∀ w ∈ disc,
    P.p x z = P.p x w ↔ P.p y (c * z) = P.p y (c * w)

/-- 微分拉回到圆盘后的系数。 -/
noncomputable def coeff (P : Uniformization X) (ω : Differential X) (x : X) (z : ℂ) : ℂ :=
  deriv (ω.W (P.p x z) ∘ P.p x) z

def SameForm (P : Uniformization X) (ω : Differential X) (x y : X) (c : ℂ) : Prop :=
  ∀ z ∈ disc, coeff P ω y (c * z) * c = coeff P ω x z

/-- 旋转引入的公因子在交叉乘积中消去。只需找到两个点使等式不成立，即可确认非仿射性。 -/
def Proportional (P : Uniformization X) (ω : Differential X) (x y : X) (c : ℂ) : Prop :=
  ∀ z ∈ disc, ∀ w ∈ disc,
    coeff P ω y (c * z) * coeff P ω x w = coeff P ω y (c * w) * coeff P ω x z

/-!
每个匹配唯一确定一个双全纯自同构，且所有双全纯自同构均由此得到。比较微分系数，
可以分别检测改变微分的自同构和非仿射自同构，从而在题设的两种情形下判定平凡性。

对于固定目标点，一个非零回返点就将候选旋转限制到有限个。紧致曲面上这样的回返点
必定存在。若只有原中心和恒等旋转能同时实现给定的有限组回返，则所有双全纯自同构
都是恒等映射。
-/
theorem main : ∀ {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (ω : Differential X) (P : Uniformization X) (x : X),
    (∀ y c, Matches P x y c ↔ ‖c‖ = 1 ∧
      ∃! f : X ≃ₜ X, Bihol f ∧ ∀ z ∈ disc, f (P.p x z) = P.p y (c * z)) ∧
    (∀ f : X ≃ₜ X, Bihol f → ∃ c, Matches P x (f x) c ∧
      ∀ z ∈ disc, f (P.p x z) = P.p (f x) (c * z)) ∧
    ((∃ f : X ≃ₜ X, Bihol f ∧ ¬ FlatLaw ω f id) ↔
      ∃ y c, Matches P x y c ∧ ¬ SameForm P ω x y c) ∧
    ((∃ f : X ≃ₜ X, Bihol f ∧ ¬ AffinePlus ω f) ↔
      ∃ y c, Matches P x y c ∧ ¬ Proportional P ω x y c) ∧
    ((∀ f : X ≃ₜ X, Bihol f → FlatLaw ω f id → f = Homeomorph.refl X) →
      ((∀ f : X ≃ₜ X, Bihol f → f = Homeomorph.refl X) ↔
        ∀ y c, Matches P x y c → SameForm P ω x y c)) ∧
    ((∀ f : X ≃ₜ X, AffinePlus ω f → f = Homeomorph.refl X) →
      ((∀ f : X ≃ₜ X, Bihol f ∨ AffinePlus ω f → f = Homeomorph.refl X) ↔
        ∀ y c, Matches P x y c → Proportional P ω x y c)) ∧
    (CompactSpace X → ∃ z ∈ disc, z ≠ 0 ∧ P.p x z = x) ∧
    (∀ z ∈ disc, z ≠ 0 → P.p x z = x → ∀ y,
      {c : ℂ | ‖c‖ = 1 ∧ P.p y (c * z) = y}.Finite ∧
      ∀ c, Matches P x y c → P.p y (c * z) = y) ∧
    (∀ S : Finset ℂ, (∀ z ∈ S, z ∈ disc ∧ P.p x z = x) →
      (∀ y c, ‖c‖ = 1 → (∀ z ∈ S, P.p y (c * z) = y) → y = x ∧ c = 1) →
      ∀ f : X ≃ₜ X, Bihol f → f = Homeomorph.refl X) := by sorry

end OMA.S_mo_447944_c2
