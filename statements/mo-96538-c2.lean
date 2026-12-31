-- corrects: mo-96538
import Mathlib

/-!
# Resampling over Bowen balls

https://mathoverflow.net/questions/96538

A negative example for the distribution question. The preference for the middle
symbol in the three-point example persists at every positive orbit length in
a compact ergodic system. The integral is the probability of resampling into A.
-/

namespace OMA.S_mo_96538_c2

open MeasureTheory

def bowenBall {X : Type} [MetricSpace X] (T : X → X) (n : ℕ) (δ : ℝ) (x : X) : Set X :=
  {y | ∀ i : ℕ, i < n → dist (T^[i] x) (T^[i] y) < δ}

noncomputable def f {X : Type} [MetricSpace X] [MeasurableSpace X]
    (T : X → X) (μ : Measure X) (A : Set X) (δ : ℝ) (n : ℕ) (x : X) : ℝ :=
  (μ (A ∩ bowenBall T n δ x)).toReal / (μ (bowenBall T n δ x)).toReal

theorem main :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (T : X ≃ₜ X) (μ : Measure X) (_ : IsProbabilityMeasure μ)
      (A : Set X) (δ : ℝ), Ergodic (⇑T) μ ∧ MeasurableSet A ∧ 0 < μ A ∧
      (μ A).toReal = 1 / 3 ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n →
        (∀ x, 0 < μ (bowenBall (⇑T) n δ x)) ∧
        (∫ x, f (⇑T) μ A δ n x ∂μ) = 4 / 9 := by sorry

end OMA.S_mo_96538_c2
