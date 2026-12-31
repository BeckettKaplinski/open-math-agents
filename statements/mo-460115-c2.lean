-- corrects: mo-460115
import Mathlib

/-!
A graph criterion for the singular implicit equation in MathOverflow 460115.
At a critical zero, test the Hessian on the vertical vector and on (1,m).
Opposite signs give a saddle with non-null vertical direction. This last
qualification matters for graphs: the saddle x*y has a vertical zero curve.
The two continuous roots straddle the test line away from the origin.
-/

namespace OMA.S_mo_460115_c2

open Set Topology

theorem main :
    ∀ (f : ℝ × ℝ → ℝ) (m : ℝ), ContDiff ℝ 2 f →
      f (0, 0) = 0 → fderiv ℝ f (0, 0) = 0 →
      deriv (deriv (fun t : ℝ => f (0, t))) 0 *
        deriv (deriv (fun t : ℝ => f (t, m * t))) 0 < 0 →
      ∃ (U : Set ℝ) (lo hi : ℝ → ℝ), IsOpen U ∧ 0 ∈ U ∧
        ContinuousOn lo U ∧ ContinuousOn hi U ∧ lo 0 = 0 ∧ hi 0 = 0 ∧
        ∀ x ∈ U, f (x, lo x) = 0 ∧ f (x, hi x) = 0 ∧
          (x ≠ 0 → lo x < m * x ∧ m * x < hi x) := by sorry

end OMA.S_mo_460115_c2
