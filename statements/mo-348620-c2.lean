-- corrects: mo-348620
import Mathlib

/-!
# The inverse Dixon function on the initial real sheet
https://mathoverflow.net/questions/348620

The canonical Weierstrass elliptic integral of the first kind between two
arguments gives a difference of inverse ℘ values on the positive square-root
sheet. The order of the endpoints below accounts for x < y. The formula
also makes sense for degenerate invariants on the indicated regular arcs.
-/
namespace OMA.S_mo_348620_c2
open Set Filter
open scoped Topology

noncomputable def weierstrassF (g₂ g₃ u v : ℝ) : ℝ :=
  ∫ t in u..v, 1 / Real.sqrt (4*t^3 - g₂*t - g₃)

noncomputable def coord (a x y : ℝ) : ℝ :=
  (x^2 - x*y + y^2 - a*(x+y) + a^2)/3 - a^2/4

theorem main : ∀ (a z : ℝ) (y : ℝ → ℝ), y 0 = 1 →
    (∀ x ∈ uIcc 0 z, DifferentiableAt ℝ y x) →
    (∀ x ∈ uIcc 0 z, ∀ᶠ t in 𝓝 x, t^3 + (y t)^3 - 3*a*t*y t = 1) →
    (∀ x ∈ uIcc 0 z, (y x)^2 - a*x ≠ 0) →
    (∀ x ∈ uIcc 0 z, x < y x) →
    (∫ x in 0..z, 1 / ((y x)^2 - a*x)) =
      weierstrassF (a*(a^3-8)/12) ((8-20*a^3-a^6)/216)
        (coord a z (y z)) ((a-2)^2/12) := by sorry

end OMA.S_mo_348620_c2
