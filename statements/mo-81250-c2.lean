-- corrects: mo-81250
import Mathlib

namespace OMA.S_mo_81250_c2

open MeasureTheory

def feasible (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1

noncomputable def moments {n : ℕ} (F : Fin n → ℝ → ℝ → ℝ) (f : ℝ → ℝ) :
    Fin n → ℝ := fun i => ∫ x, F i x (f x)

noncomputable def density {n : ℕ} (F : Fin n → ℝ → ℝ → ℝ) (p : Fin n → ℝ)
    (x t : ℝ) : ℝ := ∑ i, p i * F i x t

/-- Sufficient conditions for the pointwise method in https://mathoverflow.net/questions/81250.
For the objective H applied to a vector of Lebesgue integrals, solve the scalar
stationarity equation for the weighted density almost everywhere and clip to [0,1].
The weights must simultaneously be a subgradient of H at the resulting moments
(for differentiable convex H one uses its gradient). Thus the equations can couple
all points through the integrals. A measurable solution with monotone density
derivative gives a global minimum. -/
theorem main : ∀ (n : ℕ) (F : Fin n → ℝ → ℝ → ℝ) (H : (Fin n → ℝ) → ℝ)
    (p : Fin n → ℝ) (r : ℝ → ℝ),
    (∀ f, feasible f → ∀ i, Integrable (fun x => F i x (f x))) →
    Measurable r →
    (∀ᵐ x : ℝ, Differentiable ℝ (density F p x) ∧
      Monotone (deriv (density F p x)) ∧ deriv (density F p x) (r x) = 0) →
    let u := fun x => min 1 (max 0 (r x))
    (∀ z : Fin n → ℝ, H (moments F u) + ∑ i, p i * (z i - moments F u i) ≤ H z) →
    feasible u ∧ ∀ f, feasible f → H (moments F u) ≤ H (moments F f) := by
  sorry

end OMA.S_mo_81250_c2
