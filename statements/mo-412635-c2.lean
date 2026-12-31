-- corrects: mo-412635
import Mathlib

namespace OMA.S_mo_412635_c2

open MeasureTheory Set
open scoped ContDiff

/-!
https://mathoverflow.net/questions/412635

原题没有指定状态空间中的正则性和可控性的种类。这里研究连续漂移、无幅度限制的
时间控制和精确可控性。ODE 要求在给定时间内连接任意两点。输运方程允许到达时间
依赖于起点和终点，且仅要求能连接光滑紧支撑的概率密度。中间状态可以是一般的
可积概率密度。空间使用 Lebesgue 测度。
-/

abbrev Phase (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- 以连续控制在时间 T 内精确控制点的运动。 -/
def ODEControllable (v : Phase n → Phase n) (T : ℝ) : Prop :=
  ∀ a b : Phase n, ∃ (u x : ℝ → Phase n),
    ContinuousOn u (Icc 0 T) ∧ ContinuousOn x (Icc 0 T) ∧ x 0 = a ∧ x T = b ∧
    ∀ t ∈ Ioo 0 T, HasDerivAt x (v (x t) + u t) t

def ProbabilityDensity (f : Phase n → ℝ) : Prop :=
  Integrable f ∧ (∀ᵐ x, 0 ≤ f x) ∧ (∫ x, f x) = 1

def SmoothProbability (f : Phase n → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ProbabilityDensity f

/-- 对空间测试函数 φ 积分分部后的通量项。指示函数只乘 u，不乘密度。
保留整个通量的弱散度，因而没有忽略控制区域边界的贡献。 -/
noncomputable def fluxPairing (v : Phase n → Phase n) (Ω : Set (Phase n))
    (u : ℝ → Phase n) (ρ : ℝ → Phase n → ℝ) (φ : Phase n → ℝ) (t : ℝ) : ℝ :=
  ∫ x, fderiv ℝ φ x (ρ t x • v x + Ω.indicator (fun _ => u t) x)

/-- ρₜ + div(ρ v + 𝟙_Ω u) = 0 的积分弱形式，对每个时刻和每个光滑紧支撑
空间测试函数成立。控制只依赖于时间，允许任意 L¹ 控制。 -/
def WeakTransport (v : Phase n → Phase n) (Ω : Set (Phase n)) (T : ℝ)
    (u : ℝ → Phase n) (ρ : ℝ → Phase n → ℝ) : Prop :=
  IntegrableOn u (Ioc 0 T) ∧
  (∀ t ∈ Icc 0 T, ProbabilityDensity (ρ t)) ∧
  ∀ φ : Phase n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    IntegrableOn (fluxPairing v Ω u ρ φ) (Ioc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      (∫ x, φ x * ρ t x) - (∫ x, φ x * ρ 0 x) =
        ∫ s in Ioc 0 t, fluxPairing v Ω u ρ φ s

def TransportReaches (v : Phase n → Phase n) (Ω : Set (Phase n))
    (f g : Phase n → ℝ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∃ (u : ℝ → Phase n) (ρ : ℝ → Phase n → ℝ),
    WeakTransport v Ω T u ρ ∧ ρ 0 =ᵐ[volume] f ∧ ρ T =ᵐ[volume] g

def TransportControllable (v : Phase n → Phase n) (Ω : Set (Phase n)) : Prop :=
  ∀ f g : Phase n → ℝ, SmoothProbability f → SmoothProbability g →
    TransportReaches v Ω f g

/-- 任何连续漂移下 ODE 都可控，故输运可控蕴含点可控。反向蕴含对每个
可测控制区域都不成立。更一般地，只要漂移在非空开集 U 上消失，从任意
光滑紧支撑概率密度出发，都有支撑在 U 中的同类目标在任何正时间无法到达。 -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ Ω : Set (Phase n), MeasurableSet Ω →
      (∀ v : Phase n → Phase n, Continuous v → ∀ T : ℝ, 0 < T → ODEControllable v T) ∧
      (∀ v : Phase n → Phase n, Continuous v →
        ∀ U : Set (Phase n), IsOpen U → U.Nonempty → (∀ x ∈ U, v x = 0) →
        ∀ f : Phase n → ℝ, SmoothProbability f →
          ∃ g : Phase n → ℝ, SmoothProbability g ∧ tsupport g ⊆ U ∧
            ¬ TransportReaches v Ω f g) ∧
      ¬ (∀ v : Phase n → Phase n, Continuous v →
        (∀ T : ℝ, 0 < T → ODEControllable v T) → TransportControllable v Ω) := by
  sorry

end OMA.S_mo_412635_c2
