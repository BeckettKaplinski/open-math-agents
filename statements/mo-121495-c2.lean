-- corrects: mo-121495
import Mathlib

/-!
MathOverflow 121495, https://mathoverflow.net/questions/121495

We require centered fields with positive variance at every point.
For the given sample paths, no condition on the covariance alone can characterize
almost sure smoothness, even in this class. Existence of a smooth modification
would be a different property.
-/

namespace OMA.S_mo_121495_c2

open MeasureTheory ProbabilityTheory
open scoped ContDiff

abbrev Space (d : ℕ) := Fin d → ℝ

def RegularMarginals {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Space d → Ω → ℝ) : Prop :=
  IsGaussianProcess X P ∧ ∀ x, (∫ w, X x w ∂P) = 0 ∧ 0 < variance (X x) P

theorem main : ∀ d : ℕ, 1 ≤ d →
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Space d → Ω → ℝ),
      IsProbabilityMeasure P ∧ RegularMarginals P X ∧
        ∀ᵐ w ∂P, ContDiff ℝ ∞ (fun x => X x w) ∧
          ¬ AnalyticOnNhd ℝ (fun x => X x w) Set.univ) ∧
    ¬ ∃ C : (Space d → Space d → ℝ) → Prop,
      ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Space d → Ω → ℝ),
        IsProbabilityMeasure P → RegularMarginals P X →
        (C (fun x y => covariance (X x) (X y) P) ↔
          ∀ᵐ w ∂P, ContDiff ℝ ∞ (fun x => X x w)) := by
  sorry

end OMA.S_mo_121495_c2
