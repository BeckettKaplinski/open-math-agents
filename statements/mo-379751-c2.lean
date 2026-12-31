-- corrects: mo-379751
import Mathlib

/-!
# 非横截相交的接触分类与局部交数
https://mathoverflow.net/questions/379751/non-transverse-intersection-of-submanifolds

原帖第 2、4 问询问法向分量是否决定相交类型，以及应当分类哪个映射芽。
这里给出 J. Montaldi《On contact between submanifolds》的坐标平面形式。
取环境空间 P × N，固定子流形 P × {0}，另一子流形由浸入芽 f 参数化。
接触类型的完全不变量是法向投影芽的 𝓚 等价类。允许非孤立交点和任意维数，
包括原帖中 dim E = dim N 的互补维数情形。实光滑和实解析情形分别取
𝕜 = ℝ，r = ∞ 和 r = ω。复解析情形可取 𝕜 = ℂ，r = ω。

原帖第 1 问的平面图像情形另给出局部交数的计算。实情形按导数符号计数，
对孤立零点允许任意充分小的横截扰动。若原芽实解析，则偶数阶交数为零，
奇数阶交数由右侧符号决定。复解析情形每个横截零点贡献一，交数为原芽的阶。
扰动大小均按闭球上的一致距离衡量，并证明任意小的横截平移都可以找到。
-/

namespace OMA.S_mo_379751_c2

open Filter Topology
open scoped ContDiff

variable (𝕜 : Type) [RCLike 𝕜] (r : WithTop ℕ∞)
variable {E P N : Type}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup N] [NormedSpace 𝕜 N]

/-- 在原点附近为 C^r 且把原点映到原点。 -/
def Pointed (f : E → P) : Prop :=
  f 0 = 0 ∧ ∀ᶠ x in 𝓝 0, ContDiffAt 𝕜 r f x

def Immersion (f : E → P) : Prop :=
  Pointed 𝕜 r f ∧ Function.Injective (fderiv 𝕜 f 0)

/-- 有限维且 r ≥ 1 时，逆函数定理给出的局部微分同胚判据。 -/
def Diffeo (u : E → E) : Prop :=
  Pointed 𝕜 r u ∧ Function.Bijective (fderiv 𝕜 u 0)

/-- 环境坐标变换保持固定平面，允许对浸入芽的源作独立的坐标变换。 -/
def SameContact (f g : E → P × N) : Prop :=
  ∃ (σ : E → E) (H : P × N → P × N),
    Diffeo 𝕜 r σ ∧ Diffeo 𝕜 r H ∧
    (∀ᶠ p in 𝓝 0, (H p).2 = 0 ↔ p.2 = 0) ∧
    ∀ᶠ x in 𝓝 0, H (f x) = g (σ x)

/-- 𝓚 等价允许法向坐标变换依赖于源点。它保持零截面，并把 u 的图送到 v 的图。 -/
def KEquivalent (u v : E → N) : Prop :=
  ∃ (σ : E → E) (B : E × N → N),
    Diffeo 𝕜 r σ ∧ Diffeo 𝕜 r (fun p : E × N => (σ p.1, B p)) ∧
    (∀ᶠ p in 𝓝 0, B p = 0 ↔ p.2 = 0) ∧
    ∀ᶠ x in 𝓝 0, B (x, u x) = v (σ x)

/-- 在闭球内与坐标轴相交的参数集。 -/
def zerosIn (g : 𝕜 → 𝕜) (ρ : ℝ) : Set 𝕜 :=
  {x | ‖x‖ ≤ ρ ∧ g x = 0}

/-- 一致小扰动，在零点处横截。 -/
def TransversePerturbation (f g : 𝕜 → 𝕜) (ρ δ : ℝ) : Prop :=
  (∀ x, ‖x‖ ≤ ρ → ‖g x - f x‖ < δ) ∧ (∀ x ∈ zerosIn 𝕜 g ρ, deriv g x ≠ 0)

/-- 实直线上一个孤立零点的局部交数及其与解析阶数的关系。 -/
def RealIntersectionNumber : Prop :=
  ∀ f : ℝ → ℝ, Pointed ℝ ∞ f → (∀ᶠ x in 𝓝[≠] 0, f x ≠ 0) →
    ∃ d : ℤ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      d = (if 0 < f ρ then 1 else 0) - (if 0 < f (-ρ) then 1 else 0) ∧
      (∀ m : ℕ, AnalyticAt ℝ f 0 → analyticOrderAt f 0 = m →
        d = if Even m then 0 else if 0 < f ρ then 1 else -1) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < |t| ∧ |t| < ε ∧
        (∀ x, |x| ≤ ρ → ContDiffAt ℝ ∞ (fun y => f y - t) x) ∧
        TransversePerturbation ℝ f (fun y => f y - t) ρ ε) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ → ℝ,
        (∀ x, |x| ≤ ρ → DifferentiableAt ℝ g x) →
        TransversePerturbation ℝ f g ρ δ →
        ∃ s : Finset ℝ, (s : Set ℝ) = zerosIn ℝ g ρ ∧
          (∑ x ∈ s, if 0 < deriv g x then (1 : ℤ) else -1) = d

/-- 复解析函数芽的局部交数。有限阶排除了恒零芽。 -/
def ComplexIntersectionNumber : Prop :=
  ∀ (f : ℂ → ℂ) (m : ℕ), AnalyticAt ℂ f 0 → f 0 = 0 → analyticOrderAt f 0 = m →
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      (∀ ε : ℝ, 0 < ε → ∃ t : ℂ, 0 < ‖t‖ ∧ ‖t‖ < ε ∧
        AnalyticOnNhd ℂ (fun z => f z - t) (Metric.closedBall 0 ρ) ∧
        TransversePerturbation ℂ f (fun z => f z - t) ρ ε) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℂ → ℂ,
      AnalyticOnNhd ℂ g (Metric.closedBall 0 ρ) →
      TransversePerturbation ℂ f g ρ δ →
      (zerosIn ℂ g ρ).Finite ∧ (zerosIn ℂ g ρ).ncard = m

theorem main :
    (∀ (𝕜 : Type) [RCLike 𝕜] (r : WithTop ℕ∞), 1 ≤ r →
    ∀ (k l c : ℕ) (f g : (Fin l → 𝕜) → (Fin k → 𝕜) × (Fin c → 𝕜)),
      Immersion 𝕜 r f → Immersion 𝕜 r g →
      (SameContact 𝕜 r f g ↔ KEquivalent 𝕜 r (fun x => (f x).2) (fun x => (g x).2))) ∧
    RealIntersectionNumber ∧ ComplexIntersectionNumber := by
  sorry

end OMA.S_mo_379751_c2
