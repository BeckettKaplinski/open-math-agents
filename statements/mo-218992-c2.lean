-- corrects: mo-218992
import Mathlib

namespace OMA.S_mo_218992_c2

open Filter
open scoped ENNReal Topology

/-!
A dual sequence characterization of the spaces in MathOverflow 218992.
Every weak-star p-summable sequence in the dual is norm null.
Only pointwise summability is assumed, and the conclusion concerns
individual functionals, with no uniform estimate on tails of series.
-/

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X] (p : ℝ≥0∞) (hp : 1 < p), p ≠ ⊤ →
      letI : Fact (1 ≤ p) := ⟨hp.le⟩
      (∀ T : X →L[𝕜] lp (fun _ : ℕ => 𝕜) p, IsCompactOperator T) ↔
      ∀ f : ℕ → X →L[𝕜] 𝕜,
        (∀ x : X, Summable (fun i => ‖f i x‖ ^ p.toReal)) →
        Tendsto (fun i => ‖f i‖) atTop (𝓝 0) := by sorry

end OMA.S_mo_218992_c2
