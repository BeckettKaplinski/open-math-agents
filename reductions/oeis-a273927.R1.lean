import OMAStatements.S_oeis_a273927

-- Reduction oeis-a273927.R1 of A273927: Absolute difference between A000290(n) and the nearest term of A000578.
-- Credit: @adavidzh

namespace OMA.R_oeis_a273927_R1
open OMA.S_oeis_a273927

/-- First half. -/
def H1 : Prop :=
  ∃ (c : ℝ), c ≤ 1 ∧ 0 < c ∧ ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 →
    c * Real.sqrt (|(x : ℝ)|) < |((y : ℝ) ^ 2 - (x : ℝ) ^ 3)|

/-- Second half. -/
def H2 : Prop :=
  ∃ (c : ℝ), ¬ c ≤ 1 ∧ 0 < c ∧ ∀ x y : ℤ, y ^ 2 ≠ x ^ 3 →
    c * Real.sqrt (|(x : ℝ)|) < |((y : ℝ) ^ 2 - (x : ℝ) ^ 3)|

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a273927.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨c, _hc, hrest⟩
  exact ⟨c, hrest⟩

end OMA.R_oeis_a273927_R1
