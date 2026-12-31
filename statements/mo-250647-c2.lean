-- corrects: mo-250647
import Mathlib

namespace OMA.S_mo_250647_c2

open MeasureTheory Set Filter
open scoped Topology

/-!
Write N = n + 1. A configuration has point index first and coordinate second.
The product Lebesgue measure on the half-open unit cube has mass one and
gives independent uniform samples, with the choice of boundary immaterial.
-/
abbrev Coord (n : ℕ) := Fin (n+1) × Fin (n+1)

def cube (n : ℕ) : Set (Coord n → ℝ) :=
  univ.pi fun _ => Ico 0 1

/-- Euclidean n-volume of the convex hull of the n+1 rows, by the simplex
Gram determinant formula. Edges start at row zero. This convention gives
zero for affine dependence and ordinary distance for two points. -/
noncomputable def hullVolume (n : ℕ) (x : Coord n → ℝ) : ℝ :=
  let edge := fun (i : Fin n) (k : Fin (n+1)) => x (i.succ,k) - x (0,k)
  let G : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => ∑ k, edge i k * edge j k
  Real.sqrt G.det / n.factorial

/-- Divide each coordinate into m equal parts and average over all
configurations of lower endpoints, allowing repeated rows. -/
noncomputable def gridMean (n m : ℕ) : ℝ :=
  (∑ a : Coord n → Fin m, hullVolume n (fun i => (a i).val / (m : ℝ))) /
    (m : ℝ) ^ Fintype.card (Coord n)

/-- A general computation by convergent finite sums for the expected
codimension-one convex hull volume in the unit hypercube. -/
theorem main : ∀ n : ℕ, Tendsto (gridMean n) atTop
    (𝓝 (∫ x in cube n, hullVolume n x)) := by sorry

end OMA.S_mo_250647_c2
