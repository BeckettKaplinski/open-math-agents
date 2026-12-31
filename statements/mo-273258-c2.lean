-- corrects: mo-273258
import Mathlib

namespace OMA.S_mo_273258_c2

open Filter Topology

/-!
https://mathoverflow.net/questions/273258

Compare the X growth rates at a fixed positive X in the system of the question,
with P' = rP - hPX. Match the logistic stimulus to the same ceiling and
half-saturation input, allowing any positive steepness b. If stimulation
must vanish without P and marginal returns must diminish from the outset,
the Monod rate meets both requirements while the logistic rate meets neither.
The last limit quantifies the phase slope away from the P nullcline.
It is a statement about the vector field, not a bound uniform in X.
-/
theorem main :
    ∀ (a d r h : ℝ) (s X k b : ℝ), 0 < s → 0 < X → 0 < k → 0 < b →
    let stimulus := fun P : ℝ ↦ s * X * (P / (k + P))
    let sigmoid := fun P : ℝ ↦ s * X / (1 + Real.exp (b * (k - P)))
    let F := fun P : ℝ ↦ a + stimulus P - d * X
    let G := fun P : ℝ ↦ a + sigmoid P - d * X
    let H := fun P : ℝ ↦ r * P - h * P * X
    Tendsto stimulus atTop (𝓝 (s * X)) ∧
    Tendsto sigmoid atTop (𝓝 (s * X)) ∧
    stimulus k = s * X / 2 ∧ sigmoid k = s * X / 2 ∧
    F 0 = a - d * X ∧ a - d * X < G 0 ∧
    (∀ P : ℝ, 0 ≤ P → a - d * X ≤ F P ∧ F P < a + s * X - d * X) ∧
    (∀ P : ℝ, 0 ≤ P → HasDerivAt F (s * X * k / (k + P)^2) P) ∧
    StrictAntiOn (deriv F) (Set.Ici 0) ∧
    deriv G 0 < deriv G k ∧
    Tendsto F atTop (𝓝 (a + s * X - d * X)) ∧
    (r ≠ h * X → Tendsto (fun P ↦ P * (F P / H P)) atTop
      (𝓝 ((a + s * X - d * X) / (r - h * X)))) := by
  sorry

end OMA.S_mo_273258_c2
