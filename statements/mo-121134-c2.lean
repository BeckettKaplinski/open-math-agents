-- corrects: mo-121134
import Mathlib

open MeasureTheory Set Filter
open scoped Topology

namespace OMA.S_mo_121134_c2

noncomputable section

/-- Poisson's integral representation of the Bessel function of order zero. -/
def J₀ (x : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ)) / Real.pi

/-- The normalized integrand, including the radial Jacobian. -/
def kernel (R r L z ω c ρ k : ℝ) : ℂ :=
  (((1 / (2 * Real.pi)) ^ 2 * J₀ (ρ * R) * J₀ (ρ * r) *
    L * Real.sinc (L * k / 2) * ρ : ℝ) : ℂ) * Complex.exp (Complex.I * k * z) /
    (((ω / c) ^ 2 - (ρ ^ 2 + k ^ 2) : ℝ) : ℂ)

/-- For nonzero real frequency, wave speed and length the integral as written has
no ordinary value. Even when the sinc vanishes at the axial endpoint, a whole
interval of positive radii has a genuine simple pole. No principal value or
radiation prescription is implicit here. -/
theorem main : ∀ R r L z ω c : ℝ, ω ≠ 0 → c ≠ 0 → L ≠ 0 →
    let F := kernel R r L z ω c
    (∃ δ : ℝ, 0 < δ ∧ ∀ ρ ∈ Ioo 0 δ,
      (∃ p : ℝ, 0 < p ∧ ρ ^ 2 + p ^ 2 = (ω / c) ^ 2 ∧
        ∃ A : ℂ, A ≠ 0 ∧ Tendsto (fun k : ℝ => ((k - p : ℝ) : ℂ) * F ρ k)
          (𝓝[≠] p) (𝓝 A) ∧
          Tendsto (fun t : ℝ => ∫ k in p + t..p + 2 * t, F ρ k)
            (𝓝[>] 0) (𝓝 ((Real.log 2 : ℂ) * A))) ∧ ¬ Integrable (F ρ)) ∧
    ¬ Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by sorry

end
end OMA.S_mo_121134_c2
