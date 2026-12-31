-- corrects: mo-209900
import Mathlib

/-!
MathOverflow 209900，https://mathoverflow.net/questions/209900

对有连续代表的基，按给定顺序的部分和一致收敛到原函数的某个代表
当且仅当部分和族等度连续。这个判据适用于所有紧空间上的满支撑有限测度，
特别包括闭黎曼流形及其体积测度。

反例取闭黎曼流形 M = ℝ³/ℤ³，带标准平坦度量和体积。用全局平行标架表示梯度。
在这个模型上，H¹ 的标准 Fourier 定义要求函数及三个弱偏导都属于 L²，
弱偏导的系数为 2π i kⱼ 倍的原系数。H¹ 内积为 L² 内积加上各偏导的 L² 内积。

在这个环面上还给出无条件一致收敛的系数判据，并构造同一个 H¹ 函数，
使原级数和梯度级数对任意枚举都无法一致收敛，尽管它们在 L² 中收敛，
且有一种枚举使原级数的整列部分和几乎处处收敛到 u。
-/

namespace OMA.S_mo_209900_c2

open MeasureTheory UnitAddTorus Filter
open scoped InnerProductSpace Real

noncomputable section

def partialSums {M : Type} [MeasurableSpace M] {μ : Measure M}
    (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (φ : ℕ → M → ℂ)
    (u : Lp ℂ 2 μ) (N : ℕ) (x : M) : ℂ :=
  ∑ r ∈ Finset.range N, ⟪B r, u⟫_ℂ * φ r x

abbrev Torus := UnitAddTorus (Fin 3)
abbrev Freq := Fin 3 → ℤ
abbrev vol : Measure Torus :=
  Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle))
abbrev L2T := Lp ℂ 2 vol
abbrev basis : HilbertBasis Freq ℂ L2T := mFourierBasis

def coeff (u : L2T) (k : Freq) : ℂ := ⟪basis k, u⟫_ℂ

def symbol (j : Fin 3) (k : Freq) : ℂ := 2 * π * Complex.I * k j

def modeD (j : Fin 3) (k : Freq) : C(Torus, ℂ) := symbol j k • mFourier k

def basisD (j : Fin 3) (k : Freq) : L2T := symbol j k • basis k

/-- 平坦环面上 H¹ 弱梯度的图，按 Fourier 系数刻画。 -/
def HasH1Gradient (u : L2T) (g : Fin 3 → L2T) : Prop :=
  ∀ j k, coeff (g j) k = symbol j k * coeff u k

/-- 在紧空间上的连续函数空间中求和，即有限子集网一致收敛到给定 L² 类的代表。 -/
def UniformSum (a : Freq → C(Torus, ℂ)) (u : L2T) : Prop :=
  ∃ f : C(Torus, ℂ), (f : Torus → ℂ) =ᵐ[vol] u ∧ HasSum a f

def sums (u : L2T) (e : ℕ ≃ Freq) (N : ℕ) (x : Torus) : ℂ :=
  ∑ r ∈ Finset.range N, coeff u (e r) * mFourier (e r) x

def gradSums (u : L2T) (e : ℕ ≃ Freq) (N : ℕ) (x : Torus) (j : Fin 3) : ℂ :=
  ∑ r ∈ Finset.range N, coeff u (e r) * modeD j (e r) x

theorem main :
    (∀ (M : Type) [TopologicalSpace M] [CompactSpace M] [MeasurableSpace M]
      (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
      (B : HilbertBasis ℕ ℂ (Lp ℂ 2 μ)) (φ : ℕ → M → ℂ),
      (∀ n, Continuous (φ n)) → (∀ n, φ n =ᵐ[μ] B n) →
      ∀ u : Lp ℂ 2 μ, Equicontinuous (partialSums B φ u) ↔
        ∃ f : M → ℂ, f =ᵐ[μ] u ∧ TendstoUniformly (partialSums B φ u) f atTop) ∧
    Orthonormal ℂ basis ∧
    (∀ k, ⇑(basis k) =ᵐ[vol] mFourier k) ∧
    (∀ j k, ⇑(basisD j k) =ᵐ[vol] modeD j k) ∧
    (∀ k, HasH1Gradient (basis k) (fun j => basisD j k)) ∧
    (∀ k l : Freq, k ≠ l →
      ⟪basis k, basis l⟫_ℂ + ∑ j, ⟪basisD j k, basisD j l⟫_ℂ = 0) ∧
    (∀ k j (x : Torus), HasDerivAt
      (fun t : ℝ => mFourier k (x + Pi.single j (t : UnitAddCircle))) (modeD j k x) 0) ∧
    (∀ u : L2T, UniformSum (fun k => coeff u k • mFourier k) u ↔
      Summable (fun k => ‖coeff u k‖)) ∧
    (∀ (u : L2T) (g : Fin 3 → L2T), HasH1Gradient u g →
      ∀ j, UniformSum (fun k => coeff u k • modeD j k) (g j) ↔
        Summable (fun k => ‖symbol j k * coeff u k‖)) ∧
    (∃ (u : L2T) (g : Fin 3 → L2T), HasH1Gradient u g ∧
      HasSum (fun k => coeff u k • basis k) u ∧
      (∀ j, HasSum (fun k => coeff u k • basisD j k) (g j)) ∧
      (∃ e : ℕ ≃ Freq, ∀ᵐ x ∂vol,
        Tendsto (fun N => sums u e N x) atTop (nhds (u x))) ∧
      ∀ e : ℕ ≃ Freq,
        (¬ ∃ f, TendstoUniformly (sums u e) f atTop) ∧
        (¬ ∃ h, TendstoUniformly (gradSums u e) h atTop)) := by sorry

end

end OMA.S_mo_209900_c2
