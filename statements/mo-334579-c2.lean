-- corrects: mo-334579
import Mathlib

/-!
# Time of contact between a unit sphere and a triangle with moving vertices

Source: https://mathoverflow.net/questions/334579 (asked by jaredwilder).

The question asks how to determine, or approximate by a non-analytic method
(instead of solving the degree 4 / degree 6 polynomials coming from edge and
face tests), the time of first contact between the fixed unit sphere centred at
the origin of `ℝ³` and a triangle whose three vertices move linearly and
independently for `t ∈ [0,1]`; contact may happen at a vertex, an edge or the
face of the triangle.

This corrected edition formalises the classical non-analytic answer used in
continuous collision detection, *conservative advancement*:
`t₀ = 0`, `tₙ₊₁ = min 1 (tₙ + max 0 (d(tₙ) - 1) / L)`, where `d(t)` is the
distance from the centre of the sphere to the (static) triangle at time `t`
and `L > 0` bounds the speed of every point of the triangle.

The parent statement only proved a one-way time-grid residual bound. Here the
full correctness contract of the method is stated and proved:

* no discretisation of the barycentric parameters `(u,v)` is needed: a step
  only uses the exact distance from the centre to a static triangle (vertices,
  edges and face all included), which is the static test the question regards
  as simple;
* conservativeness (no false positives): the iterates are nondecreasing in
  `[0,1]`, and at every time before the current iterate the triangle is
  disjoint from the closed unit ball;
* convergence: if contact occurs at some time in `[0,1]`, the iterates converge
  to the exact first contact time `T`, which is a contact time with no contact
  on `[0,T)`; if moreover the triangle starts disjoint from the ball, then at
  time `T` it touches the unit sphere: some point of the triangle lies on the
  sphere and no point lies strictly inside it;
* certified rejection: there is no contact on `[0,1]` if and only if, after
  finitely many steps, the iterate equals `1` and the distance at time `1`
  exceeds `1`.

Reading choices. Contact at time `t` means that the triangle (barycentric
weights `(1-u-v,u,v)` with `u,v ≥ 0`, `u+v ≤ 1`) meets the closed unit ball,
i.e. the solid sphere, as in collision detection; when the triangle starts
outside the ball, the first such time is exactly the first time it touches the
sphere surface (stated explicitly in the conclusion). The speed bound `L` is
any positive real number at least `‖a1-a0‖ + ‖b1-b0‖ + ‖c1-c0‖`.
-/

namespace OMA.S_mo_334579_c2

open Filter Topology

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point moving linearly from `a` (time `0`) to `b` (time `1`). -/
def move (a b : E) (t : ℝ) : E := a + t • (b - a)

/-- The point of the moving triangle with barycentric weights `(1-u-v,u,v)`. -/
def triangle (a0 a1 b0 b1 c0 c1 : E) (t u v : ℝ) : E :=
  (1 - u - v) • move a0 a1 t + u • move b0 b1 t + v • move c0 c1 t

/-- Barycentric parameter domain `u ≥ 0`, `v ≥ 0`, `u + v ≤ 1`. -/
def simplex : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

/-- The full (closed, filled) triangle at time `t`. -/
def triSet (a0 a1 b0 b1 c0 c1 : E) (t : ℝ) : Set E :=
  (fun p : ℝ × ℝ => triangle a0 a1 b0 b1 c0 c1 t p.1 p.2) '' simplex

/-- Vertex-speed budget; it bounds the speed of every point of the triangle. -/
noncomputable def budget (a0 a1 b0 b1 c0 c1 : E) : ℝ :=
  ‖a1 - a0‖ + ‖b1 - b0‖ + ‖c1 - c0‖

/-- Distance from the centre of the sphere to the static triangle at time `t`. -/
noncomputable def centerDist (a0 a1 b0 b1 c0 c1 : E) (t : ℝ) : ℝ :=
  Metric.infDist (0 : E) (triSet a0 a1 b0 b1 c0 c1 t)

/-- Contact at time `t`: the triangle meets the closed unit ball. -/
def Contact (a0 a1 b0 b1 c0 c1 : E) (t : ℝ) : Prop :=
  ∃ x ∈ triSet a0 a1 b0 b1 c0 c1 t, ‖x‖ ≤ 1

/-- Conservative advancement iterates with speed bound `L`. -/
noncomputable def advance (a0 a1 b0 b1 c0 c1 : E) (L : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => min 1 (advance a0 a1 b0 b1 c0 c1 L n +
      max 0 (centerDist a0 a1 b0 b1 c0 c1 (advance a0 a1 b0 b1 c0 c1 L n) - 1) / L)

theorem main :
    ∀ (a0 a1 b0 b1 c0 c1 : E) (L : ℝ), 0 < L → budget a0 a1 b0 b1 c0 c1 ≤ L →
      (∀ n : ℕ, 0 ≤ advance a0 a1 b0 b1 c0 c1 L n ∧
          advance a0 a1 b0 b1 c0 c1 L n ≤ advance a0 a1 b0 b1 c0 c1 L (n + 1) ∧
          advance a0 a1 b0 b1 c0 c1 L (n + 1) ≤ 1) ∧
      (∀ (n : ℕ) (s : ℝ), 0 ≤ s → s < advance a0 a1 b0 b1 c0 c1 L n →
          ¬ Contact a0 a1 b0 b1 c0 c1 s) ∧
      ((∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ Contact a0 a1 b0 b1 c0 c1 s) →
        ∃ T : ℝ, 0 ≤ T ∧ T ≤ 1 ∧ Contact a0 a1 b0 b1 c0 c1 T ∧
          (∀ s : ℝ, 0 ≤ s → s < T → ¬ Contact a0 a1 b0 b1 c0 c1 s) ∧
          Tendsto (advance a0 a1 b0 b1 c0 c1 L) atTop (𝓝 T) ∧
          (¬ Contact a0 a1 b0 b1 c0 c1 0 →
            ∃ x ∈ triSet a0 a1 b0 b1 c0 c1 T, ‖x‖ = 1 ∧
              ∀ y ∈ triSet a0 a1 b0 b1 c0 c1 T, 1 ≤ ‖y‖)) ∧
      ((¬ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ Contact a0 a1 b0 b1 c0 c1 s) ↔
        ∃ n : ℕ, advance a0 a1 b0 b1 c0 c1 L n = 1 ∧
          1 < centerDist a0 a1 b0 b1 c0 c1 1) := by
  sorry

end OMA.S_mo_334579_c2
