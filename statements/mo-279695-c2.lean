-- corrects: mo-279695
import Mathlib

/-! # Isochronization of planar vector fields with center by angular rescaling
Source: https://mathoverflow.net/questions/279695

This corrects `mo-279695`, which formalized only the pointwise algebraic identity
`(x * (c * Q) - y * (c * P)) / (x ^ 2 + y ^ 2) = -1` for `c = (x ^ 2 + y ^ 2) / (y * P - x * Q)`
and did not state or prove isochronization, existence of periodic orbits, or the question's
specific quadratic system `y ∂_x - (x + x ^ 2) ∂_y`.

MO 279695 (score 2, 1 answer (score 1, not accepted), 0 comments) asks to classify all quadratic
vector fields `V = (P, Q)` with a center at `(0, 0)` such that `V' = ((x^2+y^2)/(yP-xQ)) V` has an
isochronous center at `(0, 0)`, and in particular whether `y ∂_x - (x + x ^ 2) ∂_y` has this
property. The answer states that every quadratic center has `V'` isochronous because
`dθ(V') = 1` for `dθ = (y dx - x dy) / (x^2 + y^2)`, and remarks that for any quadratic field `V`,
all closed orbits of `V'` surrounding the origin have the same length in any Riemannian metric with
orthonormal frame `{V', f (x ∂_x + y ∂_y)}` (`f > 0`).

What is stated here:
1. Pointwise identity: wherever `x^2 + y^2 ≠ 0` and `y P - x Q ≠ 0`, `angForm (rescale V) = 1`
   (equivalently `(x (c Q) - y (c P)) / (x^2 + y^2) = -1`).
2. General isochronization theorem: for any planar vector field `V` and any simple `C¹` periodic
   orbit `γ` of `V` with minimal period `T > 0` contained in `{p | p.1^2 + p.2^2 ≠ 0 ∧ cross V p ≠ 0}`,
   the curve `γ` has winding number `±1` around the origin and admits a `C¹` reparametrization `β`
   that is a simple periodic orbit of `rescale V` with exact minimal period `2π` and the same image.
3. Nondegenerate linear centers (covering all quadratic systems whose linear part has `tr = 0` and
   `det > 0`): if `V` is differentiable at `(0, 0)` with `V(0, 0) = (0, 0)` and Jacobian
   `[[a, b], [c, d]]` satisfying `a + d = 0` and `a d - b c > 0`, then there exists `δ > 0` such
   that `cross V p ≠ 0` for all `0 < p.1^2 + p.2^2 < δ^2`; hence every simple `C¹` periodic orbit
   of `V` in this punctured disk reparametrizes to a simple `2π`-periodic orbit of `rescale V`.
4. Adapted Riemannian metric (answer remark): for any `V` and any positive function `f`, at every
   point where `x^2 + y^2 ≠ 0` and `cross V p ≠ 0`, the explicit bilinear form `adaptedMetric V f p`
   is symmetric and positive definite, makes `{rescale V p, f p • p}` an orthonormal basis, and
   assigns exact length `2π` to every `C¹` `2π`-periodic orbit of `rescale V` in that locus.
5. The question's specific system `quadEx (x, y) = (y, -x - x^2)`: it has polynomial first integral
   `quadExH (x, y) = y^2 / 2 + x^2 / 2 + x^3 / 3`; on the punctured neighborhood
   `Ω = {(x, y) | -1 < x ∧ quadExH (x, y) < 1/6 ∧ (x, y) ≠ (0, 0)}` we have `cross quadEx p > 0`,
   every energy level `c ∈ (0, 1/6)` carries a `C¹` simple periodic orbit `β` of `rescale quadEx`
   with exact minimal period `2π`, constant energy `c`, and `‖β t‖^2 ≤ 6 c`, and every point of
   `Ω` lies on the `2π`-periodic orbit at its energy level.

Not stated: ruling out degenerate/nilpotent quadratic centers (where the linear part fails to have
`tr = 0` and `det > 0`) or proving global non-vanishing of `y P - x Q` on the entire period annulus
of a general quadratic center beyond a punctured neighborhood of the origin.

Credit: @Genbox, @yhay81
-/

namespace OMA.S_mo_279695_c2

/-- The cross product `y P(x, y) - x Q(x, y)` (numerator of the clockwise angular speed). -/
def cross (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 * (V p).1 - p.1 * (V p).2

/-- The angular one-form `dθ = (y dx - x dy) / (x^2 + y^2)` evaluated on `V`. -/
noncomputable def angForm (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  cross V p / (p.1 ^ 2 + p.2 ^ 2)

/-- The rescaled vector field `V' = ((x^2 + y^2) / (y P - x Q)) V`. -/
noncomputable def rescale (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let c := (p.1 ^ 2 + p.2 ^ 2) / cross V p
  (c * (V p).1, c * (V p).2)

/-- The explicit Riemannian metric making `{V'(p), f(p) • p}` orthonormal where defined. -/
noncomputable def adaptedMetric (V : ℝ × ℝ → ℝ × ℝ) (f : ℝ × ℝ → ℝ)
    (p u v : ℝ × ℝ) : ℝ :=
  let e1 := rescale V p
  let e2 := (f p * p.1, f p * p.2)
  let det := e1.1 * e2.2 - e1.2 * e2.1
  let a1 := (u.1 * e2.2 - u.2 * e2.1) / det
  let b1 := (e1.1 * u.2 - e1.2 * u.1) / det
  let a2 := (v.1 * e2.2 - v.2 * e2.1) / det
  let b2 := (e1.1 * v.2 - e1.2 * v.1) / det
  a1 * a2 + b1 * b2

/-- Simple periodic orbit of minimal period `T > 0`. -/
def IsSimplePeriodic {α : Type*} (γ : ℝ → α) (T : ℝ) : Prop :=
  0 < T ∧ (∀ s, γ (s + T) = γ s) ∧ Set.InjOn γ (Set.Ico 0 T)

/-- `C¹` integral curve of a planar vector field `V`. -/
def IsC1Orbit (V : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 1 γ ∧ ∀ s, HasDerivAt γ (V (γ s)) s

/-- The question's quadratic system `y ∂_x - (x + x^2) ∂_y`. -/
def quadEx (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, -p.1 - p.1 ^ 2)

/-- Hamiltonian first integral `y^2 / 2 + x^2 / 2 + x^3 / 3` of `quadEx`. -/
noncomputable def quadExH (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 / 2 + p.1 ^ 2 / 2 + p.1 ^ 3 / 3

/-- The punctured period neighborhood `{x > -1, H(x, y) < 1/6, (x, y) ≠ (0, 0)}`. -/
def quadExDomain : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -1 < p.1 ∧ quadExH p < 1 / 6 ∧ p ≠ (0, 0)}

theorem main :
    (∀ (V : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ),
      p.1 ^ 2 + p.2 ^ 2 ≠ 0 → cross V p ≠ 0 →
      angForm (rescale V) p = 1) ∧
    (∀ (V : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (T : ℝ),
      IsC1Orbit V γ → IsSimplePeriodic γ T →
      (∀ s, (γ s).1 ^ 2 + (γ s).2 ^ 2 ≠ 0 ∧ cross V (γ s) ≠ 0) →
      ∃ β : ℝ → ℝ × ℝ,
        IsC1Orbit (rescale V) β ∧ IsSimplePeriodic β (2 * Real.pi) ∧
        Set.range β = Set.range γ) ∧
    (∀ (V : ℝ × ℝ → ℝ × ℝ) (a b c d : ℝ),
      V (0, 0) = (0, 0) →
      HasFDerivAt (fun p : ℝ × ℝ => (V p).1)
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) →
      HasFDerivAt (fun p : ℝ × ℝ => (V p).2)
        (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) →
      a + d = 0 → 0 < a * d - b * c →
      ∃ δ : ℝ, 0 < δ ∧
        (∀ p : ℝ × ℝ, 0 < p.1 ^ 2 + p.2 ^ 2 → p.1 ^ 2 + p.2 ^ 2 < δ ^ 2 → cross V p ≠ 0) ∧
        ∀ (γ : ℝ → ℝ × ℝ) (T : ℝ),
          IsC1Orbit V γ → IsSimplePeriodic γ T →
          (∀ s, 0 < (γ s).1 ^ 2 + (γ s).2 ^ 2 ∧ (γ s).1 ^ 2 + (γ s).2 ^ 2 < δ ^ 2) →
          ∃ β : ℝ → ℝ × ℝ,
            IsC1Orbit (rescale V) β ∧ IsSimplePeriodic β (2 * Real.pi) ∧
            Set.range β = Set.range γ) ∧
    (∀ (V : ℝ × ℝ → ℝ × ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      p.1 ^ 2 + p.2 ^ 2 ≠ 0 → cross V p ≠ 0 → 0 < f p →
      (∀ u v, adaptedMetric V f p u v = adaptedMetric V f p v u) ∧
      (∀ u, u ≠ (0, 0) → 0 < adaptedMetric V f p u u) ∧
      adaptedMetric V f p (rescale V p) (rescale V p) = 1 ∧
      adaptedMetric V f p (f p * p.1, f p * p.2) (f p * p.1, f p * p.2) = 1 ∧
      adaptedMetric V f p (rescale V p) (f p * p.1, f p * p.2) = 0 ∧
      ∀ (β : ℝ → ℝ × ℝ),
        IsC1Orbit (rescale V) β →
        (∀ t, (β t).1 ^ 2 + (β t).2 ^ 2 ≠ 0 ∧ cross V (β t) ≠ 0 ∧ 0 < f (β t)) →
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt (adaptedMetric V f (β t) (deriv β t) (deriv β t))) = 2 * Real.pi) ∧
    ((∀ p : ℝ × ℝ,
        cross quadEx p = p.2 ^ 2 + p.1 ^ 2 * (1 + p.1) ∧
        HasFDerivAt quadExH
          ((p.1 + p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p ∧
        (p.1 + p.1 ^ 2) * (quadEx p).1 + p.2 * (quadEx p).2 = 0) ∧
      (∀ p ∈ quadExDomain, 0 < cross quadEx p) ∧
      (∀ c : ℝ, 0 < c → c < 1 / 6 →
        ∃ β : ℝ → ℝ × ℝ,
          IsC1Orbit (rescale quadEx) β ∧ IsSimplePeriodic β (2 * Real.pi) ∧
          (∀ t, β t ∈ quadExDomain ∧ quadExH (β t) = c ∧
            (β t).1 ^ 2 + (β t).2 ^ 2 ≤ 6 * c)) ∧
      (∀ p ∈ quadExDomain,
        ∃ β : ℝ → ℝ × ℝ,
          IsC1Orbit (rescale quadEx) β ∧ IsSimplePeriodic β (2 * Real.pi) ∧
          (∀ t, β t ∈ quadExDomain ∧ quadExH (β t) = quadExH p) ∧
          p ∈ Set.range β)) := by
  sorry

end OMA.S_mo_279695_c2
