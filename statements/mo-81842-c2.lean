-- corrects: mo-81842
import Mathlib

open MeasureTheory ProbabilityTheory Set

namespace OMA.S_mo_81842_c2

noncomputable section

/-- Centered Brownian bridge for the generator ∂xx, on the time interval [0,t].
Only the restriction to this interval enters the kernel. -/
structure Bridge {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (t : ℝ)
    (Z : ℝ → Ω → ℝ) : Prop where
  joint : Measurable (Function.uncurry Z)
  paths : ∀ᵐ ω ∂P, ContinuousOn (fun s => Z s ω) (Icc 0 t)
  gaussian : IsGaussianProcess (fun s : Icc 0 t => Z s.val) P
  centered : ∀ s ∈ Icc 0 t, ∫ ω, Z s ω ∂P = 0
  second : ∀ s ∈ Icc 0 t, Integrable (fun ω => Z s ω ^ 2) P
  covariance : ∀ s ∈ Icc 0 t, ∀ r ∈ Icc 0 t,
    (∫ ω, Z s ω * Z r ω ∂P) = 2 * (min s r - s * r / t)

def heat (t z : ℝ) : ℝ :=
  Real.exp (-(z ^ 2) / (4 * t)) / Real.sqrt (4 * Real.pi * t)

def potential (z : ℝ) : ℝ := if |z| ≤ 1 then 1 else 0

/-- Feynman–Kac fundamental solution of u_t = u_xx - 1_{[-1,1]} u
with initial mass δ_{x₀}. The bridge is traversed from x back to x₀. -/
def kernel {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ → Ω → ℝ)
    (t x₀ x : ℝ) : ℝ :=
  heat t (x - x₀) * ∫ ω, Real.exp (-(∫ s in Icc 0 t,
    potential (Z s ω + x + s * (x₀ - x) / t))) ∂P

/-- MathOverflow 81842. An explicit strict improvement on the free kernel
at the origin, obtained from occupation near the pinned endpoint. -/
theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (t x₀ : ℝ) (Z : ℝ → Ω → ℝ), 0 < t → Bridge P t Z →
    let d := min (1 / 8 : ℝ) (t / (4 * (|x₀| + 1)))
    kernel P Z t x₀ 0 ≤ heat t (-x₀) * (1 - d / 4) ∧
      heat t (-x₀) * (1 - d / 4) < heat t (-x₀) := by sorry

end

end OMA.S_mo_81842_c2
