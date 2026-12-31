-- corrects: mo-484099
import Mathlib

/-!
For https://mathoverflow.net/questions/484099 we give a factor-two approximation
valid even for arbitrarily small shifts, with no size restriction.
At each radius weight the truncated sum of relative losses of one-dimensional
Gaussian interval masses by the centered cube probability.
-/
namespace OMA.S_mo_484099_c2
open MeasureTheory ProbabilityTheory

noncomputable def gauss (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

noncomputable def F {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∫ z, (‖x + z‖ - ‖z‖) ∂gauss n

noncomputable def mass (a t : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Icc (-t - a) (t - a))

noncomputable def estimate {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), mass 0 t ^ n *
    min 1 (∑ i, (1 - mass (x i) t / mass 0 t))

theorem main : ∀ (n : ℕ) (x : Fin n → ℝ),
    estimate x / 2 ≤ F x ∧ F x ≤ estimate x := by sorry

end OMA.S_mo_484099_c2
