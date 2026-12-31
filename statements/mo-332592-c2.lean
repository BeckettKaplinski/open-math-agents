-- corrects: mo-332592
import Mathlib

/-!
MathOverflow 332592 asks for lower bounds, without requiring optimal constants.
D is the cube diameter (the norm of the all-ones vector). For positive ε one
can take k = ceil(D / ε) in positive dimension. The first bound also gives
full volume once ε reaches D. We use Lebesgue outer volume for the exact
existential blowup and allow Lebesgue measurable sets in the completed measure.
-/

namespace OMA.S_mo_332592_c2

open MeasureTheory Set WithLp
open scoped ENNReal

theorem main : ∀ (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Set (Fin n → ℝ)) (ε : ℝ), 0 ≤ ε →
    NullMeasurableSet A volume → A ⊆ Icc 0 1 → 0 < volume A →
    let D := ‖toLp p (1 : Fin n → ℝ)‖
    let B := {x : Fin n → ℝ | x ∈ Icc 0 1 ∧ ∃ a ∈ A, ‖toLp p (x - a)‖ ≤ ε}
    let v := (volume A).toReal
    let w := (volume B).toReal
    v ≤ w ∧
    (∀ t : ℝ, t ∈ Icc 0 1 → t * D ≤ ε → t ^ n ≤ w) ∧
    ∀ k : ℕ, 0 < k → D ≤ k * ε →
      v + v * (1 - v) / (k * 2 ^ n) ≤ w ∧
      (1 / 2 ≤ v → 1 / 2 + 1 / (4 * k * 2 ^ n) ≤ w) := by sorry

end OMA.S_mo_332592_c2
