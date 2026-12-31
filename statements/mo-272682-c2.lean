-- corrects: mo-272682
import Mathlib

/-!
# Weighted sum of standard Brownian bridges
https://mathoverflow.net/questions/272682

We use the standard Brownian motion construction of each bridge. The first
two identities allow arbitrary dependence. Independence of the bridges
gives a centered Gaussian process with the displayed covariance kernel,
which determines all finite-dimensional distributions.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OMA.S_mo_272682_c2

def bridge {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (t : unitInterval) (ω : Ω) : ℝ :=
  W ⟨t.val, t.property.1⟩ ω - t.val * W 1 ω

theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (m : ℕ) (W : Fin m → ℝ≥0 → Ω → ℝ) (w : Fin m → unitInterval → ℝ),
      (∀ i, IsBrownianReal (W i) P) → (∀ i t, 0 < w i t) →
      let B := fun i => bridge (W i)
      let X := fun (t : unitInterval) (ω : Ω) => ∑ i, w i t * B i t ω
      (∀ t, ∫ ω, X t ω ∂P = 0) ∧
      (∀ s t, covariance (X s) (X t) P =
        ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P) ∧
      (iIndepFun (fun i ω t => B i t ω) P →
        IsGaussianProcess X P ∧
        (∀ s t, covariance (X s) (X t) P =
          (min s.val t.val - s.val * t.val) * ∑ i, w i s * w i t) ∧
        (∀ t, P.map (X t) = gaussianReal 0
          (Real.toNNReal (t.val * (1 - t.val) * ∑ i, (w i t)^2)))) := by sorry

end OMA.S_mo_272682_c2
