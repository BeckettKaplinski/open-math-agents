-- corrects: mo-254138
import Mathlib

/-!
MathOverflow 254138. Interpret "grows by the same magnitude" as accumulating
positive increments, with no extra time weight. The supremum over all finite
ordered samples is positive variation (adding endpoints can only increase it).
The pathwise criterion applies to every continuous Itô process. For the SDE
dX = μ(t,X) dt + σ dW with constant nonzero σ, the stochastic integral is
σ W, and the integrated drift has finite variation. Even this family rules
out a generally finite interpretation.
-/
namespace OMA.S_mo_254138_c2

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

noncomputable def positiveVariation (x : ℝ≥0 → ℝ) (T : ℝ≥0) : ℝ≥0∞ :=
  ⨆ p : ℕ × {u : ℕ → ℝ≥0 // Monotone u ∧ ∀ i, u i ∈ Icc 0 T},
    ∑ i ∈ Finset.range p.1, ENNReal.ofReal (max (x (p.2.1 (i+1)) - x (p.2.1 i)) 0)

noncomputable def drift (μ : ℝ → ℝ → ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ s in (0 : ℝ)..(t : ℝ), μ s (x s.toNNReal)

theorem main :
    (∀ (x : ℝ≥0 → ℝ) (T : ℝ≥0), Continuous x →
      (positiveVariation x T ≠ ∞ ↔ BoundedVariationOn x (Icc 0 T))) ∧
    (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W X : ℝ≥0 → Ω → ℝ) (μ : ℝ → ℝ → ℝ) (σ : ℝ) (T : ℝ≥0),
      IsBrownianReal W P → σ ≠ 0 → 0 < T →
      (∀ᵐ ω ∂P, Continuous (X · ω) ∧
        IntervalIntegrable (fun s : ℝ => μ s (X s.toNNReal ω)) volume 0 T ∧
        ∀ t ∈ Icc 0 T, X t ω = X 0 ω + drift μ (X · ω) t + σ * W t ω) →
      ∀ᵐ ω ∂P, positiveVariation (X · ω) T = ∞) := by sorry

end OMA.S_mo_254138_c2
