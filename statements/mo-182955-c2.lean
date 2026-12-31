-- corrects: mo-182955
import Mathlib

namespace OMA.S_mo_182955_c2

open MeasureTheory
open scoped ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- For k independent centers uniform in S, a lower bound on the probability
that the disk interiors are pairwise disjoint. The radius can be chosen
separately for each k. Subtraction in ℝ≥0∞ truncates each factor at zero. -/
theorem main : ∀ (S : Set Plane), MeasurableSet S → volume S ≠ 0 → volume S ≠ ∞ →
    ∀ (k : ℕ) (r : ℝ), 0 ≤ r →
      let μ := ProbabilityTheory.cond volume S
      (∏ j ∈ Finset.range k, (1 - (j : ℝ≥0∞) *
        ((ENNReal.ofReal (2*r) ^ 2 * ENNReal.ofReal Real.pi) / volume S))) ≤
      (Measure.pi fun _ : Fin k => μ)
        {x : Fin k → Plane | ∀ i j, i < j → 2*r ≤ dist (x i) (x j)} := by
  sorry

end OMA.S_mo_182955_c2
