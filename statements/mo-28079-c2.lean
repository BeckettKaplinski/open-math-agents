-- corrects: mo-28079
import Mathlib

/-!
# Points on binary hemispheres of the n-sphere
MathOverflow 28079. For fixed dimension the coefficients are normalized
solid angles, given by ordinary Euclidean volumes. Only the exponents
in the inclusion-exclusion formula depend on the sample size.
-/

namespace OMA.S_mo_28079_c2

open MeasureTheory
open scoped Pointwise

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Space n) 1
abbrev SignVec (n : ℕ) := Fin n → Bool

def hemisphere {n : ℕ} (s : SignVec n) : Set (Sphere n) :=
  {x | 0 ≤ ∑ k : Fin n, (x : Space n) k * (if s k then (1 : ℝ) else -1)}

/-- The surface product measure normalized by its total mass. -/
noncomputable def sphereProb (n p : ℕ) : ℝ :=
  let μ := Measure.pi (fun _ : Fin p => (volume : Measure (Space n)).toSphere)
  μ.real {x : Fin p → Sphere n | ∃ s : SignVec n, ∀ j, x j ∈ hemisphere s} /
    μ.real Set.univ

/-- Fraction of the open unit ball swept out by radii in all the
specified hemispheres. Omitting the origin does not affect volume. -/
noncomputable def solidAngle {n : ℕ} (t : Finset (SignVec n)) : ℝ :=
  volume.real (Set.Ioo (0 : ℝ) 1 •
    (Subtype.val '' (⋂ s ∈ t, hemisphere s) : Set (Space n))) /
  volume.real (Metric.ball (0 : Space n) 1)

theorem main : ∀ n p : ℕ, 1 ≤ n →
    sphereProb n p =
      ∑ t ∈ (Finset.univ : Finset (SignVec n)).powerset with t.Nonempty,
        (-1 : ℝ) ^ (t.card + 1) * solidAngle t ^ p := by
  sorry

end OMA.S_mo_28079_c2
