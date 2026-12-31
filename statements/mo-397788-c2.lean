-- corrects: mo-397788
import Mathlib

/-!
MathOverflow 397788 asks for another criterion for general signed submartingales.
Total boundedness means that for every ε > 0 a finite collection of Lᵖ balls of
radius ε covers all the X k. It involves neither a proposed limit nor the order
of the observations.
-/

namespace OMA.S_mo_397788_c2

open MeasureTheory Filter Topology

theorem main :
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (p : ENNReal) (hp : 1 < p), p ≠ ⊤ →
      Submartingale X ℱ μ → ∀ hX : ∀ k, MemLp (X k) p μ,
      letI : Fact (1 ≤ p) := ⟨hp.le⟩
      (∃ Y : Ω → ℝ, MemLp Y p μ ∧ Tendsto (fun k => eLpNorm (X k - Y) p μ) atTop (𝓝 0)) ↔
        TotallyBounded (Set.range fun k => (hX k).toLp (X k)) := by
  sorry

end OMA.S_mo_397788_c2
