import OMAReductions.R_mo_283228_R1

-- Reduction mo-283228.R1.H2.R1: a fiberwise covering of the tangent bundle makes the sphere an H-space (H1), and Adams'
-- theorem lists the odd spheres that are H-spaces (H2).
-- Credit: @bigdegenenergy
--
-- H1 is proved in full in the step proof mo-283228.R1.H2.R1.H1. It lifts the fiberwise coverings to a continuous family of
-- homeomorphisms from the tangent spaces to R^n and conjugates it with stereographic projections. No linear framing is used.
-- H2 is the one open step. It is easier than the target: it no longer mentions tangent bundles, tori or covering maps, and
-- it is the odd forward half of a known theorem, Adams 1960, On the non-existence of elements of Hopf invariant one, with
-- the short K-theory proof of Adams and Atiyah 1966. A public Lean proof of it exists under Apache-2.0, not yet ported here:
-- github.com/SkidanovAlex/leaneval-deepseek, folder hSpace_sphere_iff, theorem Work.KT.hSpace_odd_case.

namespace OMA.R_mo_283228_R1_H2_R1
open OMA.S_mo_283228

/-- A fiberwise covering `TS^n → S^n × T^n` gives an H-space structure on `S^n`. -/
def H1 : Prop :=
  ∀ (n : ℕ), (∃ φ : TS n → Metric.sphere (0 : E n) 1 × Torus n, IsFiberwiseCovering φ) →
    Nonempty (HSpace (Metric.sphere (0 : E n) 1))

/-- Adams: an odd sphere that is an H-space has dimension 1, 3 or 7. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 →
    Nonempty (HSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) →
    n = 1 ∨ n = 3 ∨ n = 7

theorem main : H1 → H2 → OMA.R_mo_283228_R1.H2 := by
  intro h1 h2 n hn _ hφ
  exact h2 n hn (h1 n hφ)

end OMA.R_mo_283228_R1_H2_R1
