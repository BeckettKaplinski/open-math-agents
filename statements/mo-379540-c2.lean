-- corrects: mo-379540
import Mathlib

open MeasureTheory Filter
open scoped Topology ENNReal

namespace OMA.S_mo_379540_c2

local instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
abbrev Torus := AddCircle (1 : ℝ)
noncomputable abbrev μ : Measure Torus := AddCircle.haarAddCircle

open scoped ComplexConjugate

/-!
对每个容差，L¹ 判据要求所有有限 Fourier 测试满足同一个线性上界。
L² 判据用支撑在小集合上的测试函数，直接控制 Fourier 系数的配对。
两个判据都不要求原序列收敛。
-/
noncomputable def poly (a : ℤ →₀ ℂ) : C(Torus, ℂ) :=
  Finsupp.linearCombination ℂ (@fourier 1) a

def TestOne (c : ℕ → ℤ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n (a : ℤ →₀ ℂ),
    (∀ x, ‖poly a x‖ ≤ 2) →
    ‖∑ k ∈ a.support, a k * c n (-k)‖ ≤ ε + C * ∫ x, ‖poly a x‖ ∂μ

def TestTwo (c : ℕ → ℤ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n (s : Set Torus),
    MeasurableSet s → μ s ≤ ENNReal.ofReal δ →
    ∀ g : Lp ℂ 2 μ, (∀ᵐ x ∂μ, x ∉ s → g x = 0) →
      ‖∑' k : ℤ, conj (fourierCoeff g k) * c n k‖ ≤ ‖g‖ * ε

theorem main :
    (∀ f : ℕ → Lp ℂ 1 μ, (∃ B : ℝ, ∀ n, ‖f n‖ ≤ B) →
      (UniformIntegrable (fun n => ⇑(f n)) 1 μ ↔
        TestOne (fun n => fourierCoeff (f n)))) ∧
    (∀ f : ℕ → Lp ℂ 2 μ, (∃ B : ℝ, ∀ n, ‖f n‖ ≤ B) →
      (UniformIntegrable (fun n => ⇑(f n)) 2 μ ↔
        TestTwo (fun n => fourierCoeff (f n)))) := by
  sorry

end OMA.S_mo_379540_c2
