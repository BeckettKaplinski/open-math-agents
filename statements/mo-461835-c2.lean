-- corrects: mo-461835
import Mathlib

namespace OMA.S_mo_461835_c2

open Set Metric

/-- Joint local regularity on an open domain, including Hölder bounds
on all derivatives through order k (order zero means the function). -/
def Regular (k : ℕ) (α : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × E → E) (U : Set (ℝ × E)) : Prop :=
  ContDiffOn ℝ k F U ∧ ∀ p ∈ U, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ball p r ⊆ U ∧
    ∀ x ∈ ball p r, ∀ y ∈ ball p r,
      dist (F x) (F y) ≤ C * dist x y ^ α ∧
      ∀ j : ℕ, 0 < j → j ≤ k →
        dist (iteratedFDeriv ℝ j F x) (iteratedFDeriv ℝ j F y) ≤ C * dist x y ^ α

/-- MathOverflow 461835. For arbitrary finite-dimensional systems, can one
choose a jointly C^{k,α} local solution map near each initial condition?
The question places no positive lower bound on k, so k = 0 is included.
No uniqueness is required of the choice. -/
theorem main : ∀ (k : ℕ) (α : ℝ), 0 < α → α ≤ 1 →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (F : ℝ × E → E) (U : Set (ℝ × E)), IsOpen U → Regular k α F U →
    ∀ a : E, ((0 : ℝ), a) ∈ U →
    ∃ (r : ℝ) (φ : ℝ × E → E), 0 < r ∧ Regular k α φ (ball (0, a) r) ∧
      ∀ x ∈ ball a r, φ (0, x) = x ∧ ∀ t ∈ Ioo (-r) r,
        (t, φ (t, x)) ∈ U ∧ HasDerivAt (fun s => φ (s, x)) (F (t, φ (t, x))) t := by
  sorry

end OMA.S_mo_461835_c2
