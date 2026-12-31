-- corrects: mo-496987
import Mathlib

/-!
MathOverflow 496987. We test the proposed uniform O(diam(Ω)^n) bound
as the diameter tends to zero. On Euclidean balls, globally smooth functions
vanishing on the boundary restrict to W^{2,p} ∩ H¹₀ for every finite p ≥ 1.
Thus counterexamples in this class suffice, even without assuming an
endpoint elliptic estimate. The Hessian uses the Frobenius norm.
-/
namespace OMA.S_mo_496987_c2

open MeasureTheory Metric
open scoped ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

noncomputable def hess (u : Space n → ℝ) (x : Space n) (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

noncomputable def hessSize (u : Space n → ℝ) (x : Space n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, (hess u x i j)^2)

noncomputable def lap (u : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i, hess u x i i

theorem main : ∀ (n : ℕ), 0 < n → ∀ p : ℝ, 1 ≤ p →
    ∀ K δ : ℝ, 0 < K → 0 < δ →
    ∃ r : ℝ, 0 < r ∧ diam (ball (0 : Space n) r) < δ ∧
    ∃ u : Space n → ℝ, ContDiff ℝ ∞ u ∧
      (∀ x ∈ sphere (0 : Space n) r, u x = 0) ∧
      K * diam (ball (0 : Space n) r)^n *
        lpNorm (lap u) (ENNReal.ofReal p) (volume.restrict (ball 0 r)) <
        lpNorm (hessSize u) (ENNReal.ofReal p) (volume.restrict (ball 0 r)) := by sorry

end OMA.S_mo_496987_c2
